using System;
using System.Collections.Generic;
using System.Linq;
using EVE.ISXEVE;
using LavishScriptAPI;
using Metatron.ActionModules;
using Metatron.BehaviorModules.PartialBehaviors;
using Metatron.Core;
using Metatron.Core.Config;
using Metatron.Core.Interfaces;
using IShip = Metatron.Core.IShip;

namespace Metatron.BehaviorModules
{
    /// <summary>
    /// Behavior module for exploration: scan cosmic signatures, warp to relic/data sites,
    /// hack containers using the analyzer module, and loot them.
    /// </summary>
    internal class Exploration : BehaviorBase
    {
        // ─── State machine ───────────────────────────────────────────────────────
        private ExplorationStates _explorationState = ExplorationStates.Idle;

        // ─── Scanning ────────────────────────────────────────────────────────────
        /// <summary>Signatures that matched relic/data criteria and have not yet been visited.</summary>
        private readonly List<SystemSignature> _pendingSignatures = new List<SystemSignature>();
        private SystemSignature _currentSignature;

        // ─── On-site container tracking ──────────────────────────────────────────
        private readonly List<IEntityWrapper> _hackableContainers = new List<IEntityWrapper>();
        private readonly HashSet<long> _completedContainerIds = new HashSet<long>();
        private IEntityWrapper _currentContainer;

        // ─── Cargo drop-off ──────────────────────────────────────────────────────
        private bool _moveToDropOff;
        private bool _dropCargo;
        private readonly MoveToDropOffLocationPartialBehavior _moveToDropOffBehavior;
        private readonly DropOffCargoPartialBehavior _dropOffCargoBehavior;

        // ─── Timing / safety ─────────────────────────────────────────────────────
        /// <summary>Time after which a stuck-hack attempt will be aborted.</summary>
        private DateTime _hackTimeoutAt = DateTime.MaxValue;
        private const int HackTimeoutSeconds = 120;

        /// <summary>
        /// Pulse counter used to wait a few pulses after arriving at a site before
        /// declaring it clear of containers (some objects take a frame or two to load).
        /// </summary>
        private int _siteArrivalWaitCounter;
        private const int SiteArrivalWaitPulses = 5;

        private readonly RandomWaitObject _randomWaitObject;

        // ─── Group-ID constants for hackable containers ───────────────────────────
        // EVE groups known to contain hackable exploration containers
        // GroupID 357 = Intact Armor Plates (relic), 358 = Ruined Armor Plates, etc.
        // In practice the containers appear on-grid with these group IDs; we filter by
        // name keywords as a fallback when GroupIDs are not registered in the enum.
        private static readonly HashSet<int> HackableContainerGroupIds = new HashSet<int>
        {
            // Cargo containers used as hackable cans in data/relic sites
            (int)GroupIDs.CargoContainer,
            // SpawnContainers (alternate "hacking" cans in some deadspace pockets)
            (int)GroupIDs.SpawnContainer,
        };

        private static readonly HashSet<string> HackableContainerNameKeywords = new HashSet<string>(StringComparer.OrdinalIgnoreCase)
        {
            "Intact", "Ruined", "Malfunctioning",
            "Databank", "Mainframe", "Transmission",
            "Data Cache", "Relic", "Abandoned",
            "Crumbling", "Weathered", "Antique",
            "Decayed", "Looted",          // already looted – skip
        };

        /// <summary>Keywords that indicate the container has already been looted.</summary>
        private static readonly HashSet<string> LootedKeywords = new HashSet<string>(StringComparer.OrdinalIgnoreCase)
        {
            "Looted", "Empty",
        };

        // ─── Signature group keywords ─────────────────────────────────────────────
        // Only visit "Relic" and "Data" cosmic signatures; skip Combat, Wormhole, Gas.
        private static readonly HashSet<string> WantedSignatureGroups = new HashSet<string>(StringComparer.OrdinalIgnoreCase)
        {
            "Relic Site", "Data Site",
        };

        // ─── Dependencies ─────────────────────────────────────────────────────────
        private readonly IMeCache _meCache;
        private readonly IEntityProvider _entityProvider;
        private readonly IMovement _movement;
        private readonly IShip _ship;
        private readonly ISafespots _safespots;
        private readonly IIsxeveProvider _isxeveProvider;

        // ─── Constructor ──────────────────────────────────────────────────────────
        public Exploration(
            IMeCache meCache,
            IEntityProvider entityProvider,
            IMovement movement,
            IShip ship,
            ISafespots safespots,
            IIsxeveProvider isxeveProvider)
        {
            _meCache = meCache;
            _entityProvider = entityProvider;
            _movement = movement;
            _ship = ship;
            _safespots = safespots;
            _isxeveProvider = isxeveProvider;

            // Build drop-off partial behaviors using existing shared helpers, the same
            // way Salvaging.cs does (see Metatron.Core.Metatron.Initialize).
            _moveToDropOffBehavior = new MoveToDropOffLocationPartialBehavior(
                _movement,
                _entityProvider,
                Core.Metatron.Config.CargoConfig,
                Core.Metatron.BookMarkCache,
                Core.Metatron.Bookmarks,
                Core.Metatron.Config.MovementConfig,
                _meCache,
                new MathUtility(),
                _isxeveProvider);

            _dropOffCargoBehavior = new DropOffCargoPartialBehavior(
                Core.Metatron.EveWindowProvider,
                Core.Metatron.Config.CargoConfig,
                Core.Metatron.Config.MainConfig,
                Core.Metatron.Config.MiningConfig,
                _meCache,
                _ship,
                Core.Metatron.Station,
                Core.Metatron.JetCan,
                _entityProvider,
                Core.Metatron.EventCommunications);

            // Register with the BehaviorManager so it gets pulsed when Exploration mode is active.
            BehaviorManager.BehaviorsToPulse.Add(BotModes.Exploration, this);
            ModuleName = "Exploration";
            IsEnabled = true;
            PulseFrequency = 2;

            _randomWaitObject = new RandomWaitObject(ModuleName);
            _randomWaitObject.AddWait(new KeyValuePair<int, int>(30, 70), 5);
            _randomWaitObject.AddWait(new KeyValuePair<int, int>(5, 15), 10);
        }

        // ═════════════════════════════════════════════════════════════════════════
        // Pulse entry-point
        // ═════════════════════════════════════════════════════════════════════════

        public override void Pulse()
        {
            if (!ShouldPulse())
                return;

            // Skip while warping or otherwise moving (but allow Approach-type movement).
            if (_movement.IsMoving && _movement.MovementType != MovementTypes.Approach)
                return;

            if (!_ship.IsInventoryReady)
                return;

            StartPulseProfiling();

            if (_meCache.InSpace)
                RefreshHackableContainers();

            SetPulseState();
            ProcessPulseState();

            EndPulseProfiling();
        }

        // ═════════════════════════════════════════════════════════════════════════
        // State machine: SetPulseState
        // ═════════════════════════════════════════════════════════════════════════

        protected override void SetPulseState()
        {
            var methodName = "SetPulseState";
            LogTrace(methodName);

            // ── Defense override ────────────────────────────────────────────────
            if (Core.Metatron.Defense.IsFleeing)
            {
                _explorationState = ExplorationStates.Defend;
                return;
            }

            // ── Cargo-full gate ─────────────────────────────────────────────────
            if (IsCargoFull())
            {
                _moveToDropOff = true;
            }

            if (_moveToDropOff)
            {
                _explorationState = ExplorationStates.MoveToDropoff;
                return;
            }

            if (_dropCargo)
            {
                _explorationState = ExplorationStates.Dropoff;
                return;
            }

            // ── In station → undock and scan ───────────────────────────────────
            if (_meCache.InStation)
            {
                _explorationState = ExplorationStates.Scan;
                return;
            }

            // ── Normal flow: honour the current state unless overridden above ──
            // SetPulseState is intentionally lightweight here – the detailed
            // transitions happen inside each ProcessPulseState handler.
            if (_explorationState == ExplorationStates.Idle)
                _explorationState = ExplorationStates.Scan;
        }

        // ═════════════════════════════════════════════════════════════════════════
        // State machine: ProcessPulseState
        // ═════════════════════════════════════════════════════════════════════════

        protected override void ProcessPulseState()
        {
            var methodName = "ProcessPulseState";
            LogTrace(methodName);

            switch (_explorationState)
            {
                case ExplorationStates.Idle:
                    break;

                case ExplorationStates.Defend:
                    _hackableContainers.Clear();
                    break;

                case ExplorationStates.Scan:
                    DoScan();
                    break;

                case ExplorationStates.AnalyzeResults:
                    DoAnalyzeResults();
                    break;

                case ExplorationStates.WarpToSite:
                    DoWarpToSite();
                    break;

                case ExplorationStates.ApproachContainer:
                    DoApproachContainer();
                    break;

                case ExplorationStates.ActivateAnalyzer:
                    DoActivateAnalyzer();
                    break;

                case ExplorationStates.Hacking:
                    DoHacking();
                    break;

                case ExplorationStates.LootContainer:
                    DoLootContainer();
                    break;

                case ExplorationStates.NextContainer:
                    DoNextContainer();
                    break;

                case ExplorationStates.MoveToDropoff:
                    DoMoveToDropoff();
                    break;

                case ExplorationStates.Dropoff:
                    DoDropoff();
                    break;

                case ExplorationStates.Done:
                    // Site complete: return to scanning.
                    _currentSignature = null;
                    _completedContainerIds.Clear();
                    _pendingSignatures.Clear();
                    _explorationState = ExplorationStates.Scan;
                    break;

                case ExplorationStates.Error:
                    if (!_safespots.IsSafe())
                        _movement.QueueDestination(_safespots.GetSafeSpot());
                    break;
            }
        }

        // ─────────────────────────────────────────────────────────────────────────
        // Cleanup stubs (required by BehaviorBase)
        // ─────────────────────────────────────────────────────────────────────────

        protected override void _setCleanupState() { }
        protected override void _processCleanupState() { }

        // ═════════════════════════════════════════════════════════════════════════
        // State handlers
        // ═════════════════════════════════════════════════════════════════════════

        /// <summary>
        /// Scan: call GetSignatures on the system scanner and move to AnalyzeResults.
        /// When in station, undock first.
        /// </summary>
        private void DoScan()
        {
            var methodName = "DoScan";
            LogTrace(methodName);

            if (_meCache.InStation)
            {
                LogMessage(methodName, LogSeverityTypes.Standard, "In station – undocking to scan.");
                _movement.QueueDestination(new Destination(DestinationTypes.Undock, string.Empty));
                return;
            }

            if (_randomWaitObject.ShouldWait())
                return;

            // Retrieve cosmic signatures from the system scanner.
            // GetSignatures() returns an IList<SystemSignature>. The probe window must
            // be open (or sensor overlay active) for results to be populated; if the list
            // is empty we stay in Scan and retry next pulse.
            var scanner = _meCache.Ship.Ship.Scanners.System;
            var signatures = scanner.GetSignatures();

            if (signatures == null || signatures.Count == 0)
            {
                LogMessage(methodName, LogSeverityTypes.Debug,
                    "No signatures returned from system scanner. " +
                    "Ensure probe scanner window is open and probes have been launched.");
                // Stay in Scan; we will retry on the next pulse.
                return;
            }

            LogMessage(methodName, LogSeverityTypes.Standard,
                "GetSignatures returned {0} result(s).", signatures.Count);

            _pendingSignatures.Clear();
            _pendingSignatures.AddRange(signatures);

            _explorationState = ExplorationStates.AnalyzeResults;
        }

        /// <summary>
        /// AnalyzeResults: filter the signature list to relic/data sites that are
        /// warpable and not already visited.
        /// </summary>
        private void DoAnalyzeResults()
        {
            var methodName = "DoAnalyzeResults";
            LogTrace(methodName);

            var candidates = _pendingSignatures
                .Where(s => s.IsWarpable && IsWantedSignatureGroup(s.Group))
                .ToList();

            if (candidates.Count == 0)
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "No relic/data sites found in current signature list. Returning to Scan.");
                _explorationState = ExplorationStates.Scan;
                return;
            }

            // Pick the first available site. Future enhancement: order by signal strength
            // or distance to prefer closer / stronger signatures.
            _currentSignature = candidates.First();

            LogMessage(methodName, LogSeverityTypes.Standard,
                "Selected signature \"{0}\" (Group: {1}, SignalStrength: {2:F1}%).",
                _currentSignature.Name, _currentSignature.Group, _currentSignature.SignalStrength);

            _pendingSignatures.Remove(_currentSignature);
            _completedContainerIds.Clear();
            _siteArrivalWaitCounter = SiteArrivalWaitPulses;
            _explorationState = ExplorationStates.WarpToSite;
        }

        /// <summary>
        /// WarpToSite: command the ship to warp to the selected signature.
        /// The movement system will handle the warp; we wait until not moving.
        /// </summary>
        private void DoWarpToSite()
        {
            var methodName = "DoWarpToSite";
            LogTrace(methodName);

            if (_currentSignature == null)
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "No current signature set. Returning to Scan.");
                _explorationState = ExplorationStates.Scan;
                return;
            }

            // Safety: abort if NPCs are on grid — this site may be a combat site.
            if (NpcsOnGrid())
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "NPCs detected on grid while approaching site \"{0}\". Skipping.",
                    _currentSignature.Name);
                _explorationState = ExplorationStates.AnalyzeResults;
                return;
            }

            if (_movement.IsMoving)
            {
                // Still warping — wait.
                return;
            }

            // Check if we've just arrived (wait a few pulses for grid to load).
            if (_siteArrivalWaitCounter > 0)
            {
                // Trigger the warp on the first pass.
                if (_siteArrivalWaitCounter == SiteArrivalWaitPulses)
                {
                    LogMessage(methodName, LogSeverityTypes.Standard,
                        "Warping to site \"{0}\".", _currentSignature.Name);

                    // Use ISXEVEWrapper's built-in WarpTo on the SystemSignature object
                    // (10 km landing distance).
                    _currentSignature.WarpTo(10000, false);
                }
                _siteArrivalWaitCounter--;
                return;
            }

            // We have arrived. Refresh containers and proceed.
            RefreshHackableContainers();

            if (_hackableContainers.Count == 0)
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "No hackable containers found at site \"{0}\". Moving to next signature.",
                    _currentSignature.Name);
                _explorationState = _pendingSignatures.Count > 0
                    ? ExplorationStates.AnalyzeResults
                    : ExplorationStates.Done;
                return;
            }

            LogMessage(methodName, LogSeverityTypes.Standard,
                "Arrived at site \"{0}\". Found {1} hackable container(s).",
                _currentSignature.Name, _hackableContainers.Count);

            _explorationState = ExplorationStates.ApproachContainer;
        }

        /// <summary>
        /// ApproachContainer: move within activation range of the current container.
        /// </summary>
        private void DoApproachContainer()
        {
            var methodName = "DoApproachContainer";
            LogTrace(methodName);

            // Safety: flee if we're taking damage.
            if (Core.Metatron.Defense.IsFleeing)
            {
                _explorationState = ExplorationStates.Defend;
                return;
            }

            _currentContainer = PickNextContainer();
            if (_currentContainer == null)
            {
                LogMessage(methodName, LogSeverityTypes.Debug,
                    "No more containers to hack at this site.");
                _explorationState = ExplorationStates.Done;
                return;
            }

            // Analyzer modules typically have a range of 5–10 km; approach to 2500 m.
            const double ActivationRange = 2500.0;

            if (_currentContainer.Distance > ActivationRange)
            {
                if (!_movement.IsMoving)
                {
                    LogMessage(methodName, LogSeverityTypes.Debug,
                        "Approaching container \"{0}\" at {1:F0} m.",
                        _currentContainer.Name, _currentContainer.Distance);
                    _movement.QueueDestination(
                        new Destination(DestinationTypes.Entity, _currentContainer.ID, ActivationRange));
                }
                return;
            }

            // Within range – lock and proceed to analyzer activation.
            if (!_currentContainer.IsLockedTarget && !_currentContainer.BeingTargeted)
            {
                LogMessage(methodName, LogSeverityTypes.Debug,
                    "Locking container \"{0}\".", _currentContainer.Name);
                _currentContainer.LockTarget();
            }

            if (_currentContainer.IsLockedTarget)
            {
                _explorationState = ExplorationStates.ActivateAnalyzer;
            }
        }

        /// <summary>
        /// ActivateAnalyzer: activate the relic or data analyzer module on the locked container.
        /// The DataMiner group covers both Relic Analyzer (type 21837) and
        /// Data Analyzer (type 22175) modules; we use all fitted modules in that group.
        /// </summary>
        private void DoActivateAnalyzer()
        {
            var methodName = "DoActivateAnalyzer";
            LogTrace(methodName);

            if (_currentContainer == null || !_currentContainer.IsLockedTarget)
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "Container is no longer locked. Returning to ApproachContainer.");
                _explorationState = ExplorationStates.ApproachContainer;
                return;
            }

            // Gather analyzer modules from the ship's AllModules list.
            var analyzerModules = _ship.AllModules
                .Where(m => m.ToItem.GroupID == (int)GroupIDs.DataMiner)
                .ToList();

            if (analyzerModules.Count == 0)
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "No analyzer module (DataMiner group) found on ship. Cannot hack containers.");
                _explorationState = ExplorationStates.Error;
                return;
            }

            var analyzerModule = analyzerModules.First();

            if (analyzerModule.IsActive)
            {
                // Module already active — hacking minigame should be running.
                LogMessage(methodName, LogSeverityTypes.Debug,
                    "Analyzer module already active. Entering Hacking state.");
                _hackTimeoutAt = DateTime.Now.AddSeconds(HackTimeoutSeconds);
                _explorationState = ExplorationStates.Hacking;
                return;
            }

            if (!analyzerModule.IsDeactivating)
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "Activating analyzer on container \"{0}\" (ID: {1}).",
                    _currentContainer.Name, _currentContainer.ID);
                analyzerModule.Activate(_currentContainer.ID);
            }
            // Wait for next pulse to confirm activation.
        }

        /// <summary>
        /// Hacking: automated hacking minigame logic.
        ///
        /// ISXEVE does NOT expose a hacking-minigame API (no node graph, no node types,
        /// no programmatic click-on-node). The hacking mini-game runs entirely inside
        /// EVE's own UI layer and there are no ISXEVE datatypes for HackingNode or
        /// similar. Confirmed by exhaustive search of ISXEVEChanges.txt and
        /// ISXEVEWrapper.XML — no such API exists as of ISXEVE 35.
        ///
        /// What IS available:
        ///   - module.IsActive — whether the analyzer is still running.
        ///   - Container disappears (or name changes) when hacking succeeds/fails.
        ///
        /// Therefore our automated "strategy" is:
        ///   1. Keep the analyzer active on the target container.
        ///   2. Poll every pulse. If the analyzer is no longer active it either:
        ///      a) Completed successfully  → container should now be openable → LootContainer
        ///      b) Failed (coherer ran out) → container may have exploded / remained closed
        ///      In both cases we attempt to loot and then move on.
        ///   3. If a configured timeout elapses, abort this container and move to the next.
        ///
        /// Human interaction is still required inside the mini-game UI; this code
        /// simply guards the activation/deactivation lifecycle and handles recovery.
        /// If future ISXEVE versions expose a hacking API the DoHacking method is the
        /// correct place to implement the greedy strategy described in the task spec.
        /// </summary>
        private void DoHacking()
        {
            var methodName = "DoHacking";
            LogTrace(methodName);

            // Safety: abort if taking damage.
            if (Core.Metatron.Defense.IsFleeing)
            {
                AbortCurrentHack();
                _explorationState = ExplorationStates.Defend;
                return;
            }

            // Timeout guard.
            if (DateTime.Now > _hackTimeoutAt)
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "Hack timed out on container \"{0}\". Marking as complete and moving on.",
                    _currentContainer?.Name ?? "<null>");
                if (_currentContainer != null)
                    _completedContainerIds.Add(_currentContainer.ID);
                AbortCurrentHack();
                _explorationState = ExplorationStates.NextContainer;
                return;
            }

            // Check whether the analyzer is still running.
            var analyzerModules = _ship.AllModules
                .Where(m => m.ToItem.GroupID == (int)GroupIDs.DataMiner && m.IsActive)
                .ToList();

            if (analyzerModules.Any())
            {
                // Still hacking — wait for the minigame to resolve.
                LogMessage(methodName, LogSeverityTypes.Debug,
                    "Analyzer still active. Waiting for mini-game to complete " +
                    "(remaining timeout: {0:F0}s).",
                    (_hackTimeoutAt - DateTime.Now).TotalSeconds);
                return;
            }

            // Analyzer is no longer active: hack finished (success or failure).
            LogMessage(methodName, LogSeverityTypes.Standard,
                "Analyzer deactivated – hacking complete for container \"{0}\".",
                _currentContainer?.Name ?? "<null>");

            _explorationState = ExplorationStates.LootContainer;
        }

        /// <summary>
        /// LootContainer: loot the hacked container by queuing it in the TargetQueue
        /// with a LootSalvage action — the same approach Salvaging.cs uses for wrecks.
        /// </summary>
        private void DoLootContainer()
        {
            var methodName = "DoLootContainer";
            LogTrace(methodName);

            if (_currentContainer == null)
            {
                LogMessage(methodName, LogSeverityTypes.Debug,
                    "No current container reference. Moving to NextContainer.");
                _explorationState = ExplorationStates.NextContainer;
                return;
            }

            // Re-resolve the entity in case it refreshed after hacking.
            var container = _entityProvider.EntityWrappers
                .FirstOrDefault(e => e.ID == _currentContainer.ID);

            if (container == null)
            {
                // Container is gone (exploded / despawned after a failed hack).
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "Container \"{0}\" no longer on grid after hacking.",
                    _currentContainer.Name);
                _completedContainerIds.Add(_currentContainer.ID);
                _explorationState = ExplorationStates.NextContainer;
                return;
            }

            // Queue the container for looting.
            if (!Core.Metatron.TargetQueue.IsQueued(container.ID))
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "Queueing container \"{0}\" ({1}) for looting.",
                    container.Name, container.ID);
                Core.Metatron.TargetQueue.EnqueueTarget(
                    container.ID,
                    (int)TargetPriorities.Wreck_TractorSalvage,
                    TargetTypes.LootSalvage);
            }

            // Mark complete and proceed to next container.
            _completedContainerIds.Add(_currentContainer.ID);
            _currentContainer = null;
            _explorationState = ExplorationStates.NextContainer;
        }

        /// <summary>
        /// NextContainer: pick the next unhacked container, or declare the site done.
        /// </summary>
        private void DoNextContainer()
        {
            var methodName = "DoNextContainer";
            LogTrace(methodName);

            // Refresh the container list.
            RefreshHackableContainers();

            var next = PickNextContainer();
            if (next == null)
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "All containers at site \"{0}\" have been processed.",
                    _currentSignature?.Name ?? "<unknown>");
                _explorationState = ExplorationStates.Done;
                return;
            }

            _currentContainer = next;
            LogMessage(methodName, LogSeverityTypes.Standard,
                "Moving to next container: \"{0}\" ({1}).", next.Name, next.ID);
            _explorationState = ExplorationStates.ApproachContainer;
        }

        // ─── Drop-off handlers ────────────────────────────────────────────────────

        private void DoMoveToDropoff()
        {
            var methodName = "DoMoveToDropoff";
            LogTrace(methodName);

            LogMessage(methodName, LogSeverityTypes.Standard, "Cargo full – moving to drop-off location.");
            var result = _moveToDropOffBehavior.Execute();
            if (result == BehaviorExecutionResults.Complete)
            {
                _moveToDropOff = false;
                _dropCargo = true;
            }
        }

        private void DoDropoff()
        {
            var methodName = "DoDropoff";
            LogTrace(methodName);

            var result = _dropOffCargoBehavior.Execute();
            if (result == BehaviorExecutionResults.Complete)
            {
                _dropCargo = false;
                // Resume scanning after dropping off cargo.
                _explorationState = ExplorationStates.Scan;
            }
        }

        // ═════════════════════════════════════════════════════════════════════════
        // Helpers
        // ═════════════════════════════════════════════════════════════════════════

        /// <summary>
        /// Rebuild the list of hackable containers visible on the current grid.
        /// Filters by GroupID and name keywords; ignores already-completed containers.
        /// </summary>
        private void RefreshHackableContainers()
        {
            _hackableContainers.Clear();

            var candidates = _entityProvider.EntityWrappers
                .Where(e => e.Distance < (int)Ranges.Warp
                    && HackableContainerGroupIds.Contains(e.GroupID)
                    && !_completedContainerIds.Contains(e.ID)
                    && !IsLootedContainer(e.Name)
                    && ContainerNameMatchesExploration(e.Name))
                .OrderBy(e => e.Distance)
                .ToList();

            _hackableContainers.AddRange(candidates);
        }

        /// <summary>
        /// Pick the nearest container that has not yet been completed.
        /// </summary>
        private IEntityWrapper PickNextContainer()
        {
            return _hackableContainers
                .Where(e => !_completedContainerIds.Contains(e.ID))
                .OrderBy(e => e.Distance)
                .FirstOrDefault();
        }

        /// <summary>
        /// Returns true if the signature's Group string matches a wanted exploration site type.
        /// Handles null/empty group gracefully.
        /// </summary>
        private static bool IsWantedSignatureGroup(string group)
        {
            if (string.IsNullOrEmpty(group))
                return false;
            return WantedSignatureGroups.Any(k => group.IndexOf(k, StringComparison.OrdinalIgnoreCase) >= 0);
        }

        /// <summary>
        /// Returns true when a container's name contains at least one known exploration keyword.
        /// Used as a secondary filter on top of GroupID to reduce false positives
        /// (e.g. civilian cargo containers that share GroupID 12).
        /// </summary>
        private static bool ContainerNameMatchesExploration(string name)
        {
            if (string.IsNullOrEmpty(name))
                return false;
            return HackableContainerNameKeywords
                .Any(k => name.IndexOf(k, StringComparison.OrdinalIgnoreCase) >= 0);
        }

        /// <summary>Returns true when the container name suggests it has already been looted.</summary>
        private static bool IsLootedContainer(string name)
        {
            if (string.IsNullOrEmpty(name))
                return false;
            return LootedKeywords
                .Any(k => name.IndexOf(k, StringComparison.OrdinalIgnoreCase) >= 0);
        }

        /// <summary>Returns true if any hostile NPC entity is on the current grid.</summary>
        private bool NpcsOnGrid()
        {
            return _entityProvider.EntityWrappers.Any(e =>
                e.IsNPC
                && e.CategoryID == (int)CategoryIDs.Entity
                && !Core.Metatron.Attackers.IsConcordTarget(e.GroupID)
                && Core.Metatron.Attackers.IsRatTarget(e)
                && e.Distance < (int)Ranges.Warp);
        }

        /// <summary>
        /// Returns true if cargo exceeds 90% capacity.
        /// Uses the ShipCache's UsedCargoCapacity / CargoCapacity members.
        /// </summary>
        private bool IsCargoFull()
        {
            var capacity = _meCache.Ship.CargoCapacity;
            if (capacity <= 0) return false;

            var used = _meCache.Ship.UsedCargoCapacity;
            var pct = used / capacity;
            return pct >= 0.90;
        }

        /// <summary>
        /// Deactivate the analyzer module to abort an in-progress hack.
        /// </summary>
        private void AbortCurrentHack()
        {
            var methodName = "AbortCurrentHack";
            LogTrace(methodName);

            var activeAnalyzers = _ship.AllModules
                .Where(m => m.ToItem.GroupID == (int)GroupIDs.DataMiner && m.IsActive)
                .ToList();

            if (activeAnalyzers.Any())
            {
                LogMessage(methodName, LogSeverityTypes.Standard,
                    "Deactivating analyzer module to abort hack.");
                _ship.DeactivateModuleList(activeAnalyzers, true);
            }

            if (_currentContainer != null && _currentContainer.IsLockedTarget)
                _currentContainer.UnlockTarget();

            _hackTimeoutAt = DateTime.MaxValue;
        }
    }

    // ═════════════════════════════════════════════════════════════════════════════
    // State enum
    // ═════════════════════════════════════════════════════════════════════════════

    public enum ExplorationStates
    {
        /// <summary>Waiting to start.</summary>
        Idle,
        /// <summary>Defense module has flagged a flee condition.</summary>
        Defend,
        /// <summary>Call GetSignatures and collect results.</summary>
        Scan,
        /// <summary>Filter results for relic/data sites.</summary>
        AnalyzeResults,
        /// <summary>Warp to the selected signature.</summary>
        WarpToSite,
        /// <summary>Approach the next hackable container.</summary>
        ApproachContainer,
        /// <summary>Activate the relic/data analyzer on the container.</summary>
        ActivateAnalyzer,
        /// <summary>Monitor the hacking minigame until it completes.</summary>
        Hacking,
        /// <summary>Queue the container for looting.</summary>
        LootContainer,
        /// <summary>Move to the next container or declare site done.</summary>
        NextContainer,
        /// <summary>Navigate to the cargo drop-off location.</summary>
        MoveToDropoff,
        /// <summary>Transfer cargo at the drop-off location.</summary>
        Dropoff,
        /// <summary>Site cleared; return to scanning.</summary>
        Done,
        /// <summary>Unrecoverable error; proceed to safespot.</summary>
        Error,
    }
}
