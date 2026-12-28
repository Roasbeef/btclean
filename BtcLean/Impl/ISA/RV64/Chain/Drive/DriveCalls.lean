import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveReads
import BtcLean.Impl.ISA.RV64.Chain.Tip.TraceAt

/-!
  # What `ActivateBestChain` of Core needs from other functions

  The loop calls the step of the chain activation, the search for the best candidate and some
  functions that lock, report and write to the disk. This file states what it needs from them.
  The fields are claims about functions of the binary, so each of them needs a proof.

  Two of them have proofs that are not yet joined to these claims: the step
  (`leads_activateStep`) and the search (`leads_findMostWork`).
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {σ : Type}

/-- The call has kept the state `s` and the references `cs`. -/
def Unmoved (M : DriveModel σ) (s : σ) (cs : List Word) : σ → (Nat → Word) → Memory → Prop :=
  fun t _ heap => t = s ∧ M.holds s cs heap

/-- The locks that the function takes. -/
def DrivePlace.locks (P : DrivePlace) : List Word := [P.main, P.state, P.waiting + 88#64]

/-- The functions that `ActivateBestChain` calls. The verdict is at `verdict`. -/
structure DriveCalls (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : DrivePlace)
    (M : DriveModel σ) (verdict : Word) : Prop where
  /-- The function pointers that the program jumps to are even. -/
  even : P.lock.toNat % 2 = 0 ∧ P.unlock.toNat % 2 = 0 ∧ P.notify.toNat % 2 = 0
  /-- So is the pointer to the function that restarts the indexes. -/
  restart : ∀ {s cs m}, M.holds s cs m → (readLE m (P.chainman + 1816#64) 8).toNat % 2 = 0
  /-- The words that the function reads itself. -/
  reads : ∀ {s cs m}, M.holds s cs m → DriveReads p P M s m
  /-- Stores outside the node keep the state. -/
  settles : ∀ {s cs m heap S}, M.holds s cs m → H.Keeps S m heap → Frozen p m heap →
    (∀ q ∈ S, Outer (M.parts s) q) → M.holds s cs heap
  /-- There is room for the list of connected blocks. -/
  roomy : ∀ {s m}, M.holds s [] m → ∃ k, H.room m (k + units 24)
  /-- The function that takes a lock returns zero. -/
  locks : ∀ {s cs r m}, DriveReady p H M s r m → M.holds s cs m → r 10 ∈ P.locks →
    DriveDoes p lib H M s P.lock r m [] [] fun t q heap => q 10 = 0#64 ∧ Unmoved M s cs t q heap
  /-- `unique_lock::unlock` gives back the lock of the record at A0. -/
  unlocks : ∀ {s cs r m}, DriveReady p H M s r m → M.holds s cs m → readLE m (r 10) 8 ∈ P.locks →
    DriveDoes p lib H M s 744328#64 r m [] [(r 10, 16)] (Unmoved M s cs)
  /-- The function of the thread library that gives a lock back. -/
  frees : ∀ {s cs r m}, DriveReady p H M s r m → M.holds s cs m → r 10 ∈ P.locks →
    DriveDoes p lib H M s P.unlock r m [] [] (Unmoved M s cs)
  /-- `CallbacksPending` counts the events that wait. -/
  pending : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.signals →
    DriveDoes p lib H M s 3137000#64 r m [] [] (Unmoved M s [])
  /-- `SyncWithValidationInterfaceQueue` waits for the events. -/
  syncs : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.signals →
    DriveDoes p lib H M s 3139470#64 r m [] [] (Unmoved M s [])
  /-- `IsInitialBlockDownload` tells whether the node still catches up. -/
  initial : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.chainman →
    DriveDoes p lib H M s 2964444#64 r m [] [] (Unmoved M s [])
  /-- `CBlockHeader::GetHash` writes the hash of a block. -/
  hashes : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → H.Owned m (r 10) 32 →
    Owned p.readable p.writable 8 (r 10, 32) →
      DriveDoes p lib H M s 6564522#64 r m [] [(r 10, 32)] (Unmoved M s [])
  /-- `FindMostWorkChain` returns the best candidate. It may drop candidates that cannot be
  used. -/
  finds : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.state →
    DriveDoes p lib H M s 2915952#64 r m [] [] fun t q heap =>
      M.holds t [] heap ∧ q 10 = M.best t ∧ M.tip t = M.tip s ∧ M.rank t ≤ M.rank s
  /-- `ActivateBestChainStep` moves the active chain toward the best candidate. It adds the
  connected blocks to the list at A5, and it gets one reference to each of them. It returns zero
  for an error of the system. Else it has made progress. The flag at A4 says that a block of the
  branch has failed. If no block has failed, the best candidate is the same. -/
  steps : ∀ {s r m b}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.state →
    r 11 = verdict → r 12 = M.best s → M.best s ≠ 0#64 → M.best s ≠ M.tip s →
    readLE m (r 14) 1 = 0#64 → TraceAt p H (r 15) b 1 [] m →
    DriveDoes p lib H M s 3063148#64 r m [(b, 24)] [(r 14, 1), (r 15, 24)] fun t q heap =>
      ∃ b' cap' xs, TraceAt p H (r 15) b' cap' xs heap ∧
        (∀ a n, H.Owned m a n → Apart (b, 24) (a, n) → Apart (b', 8 * (3 * cap')) (a, n)) ∧
        (∀ x ∈ xs, x.entry ≠ 0#64 ∧ x.block ≠ 0#64 ∧ x.control ≠ 0#64) ∧
        M.holds t (xs.map (·.control)) heap ∧
        (q 10 ≠ 0#64 → M.rank t < M.rank s ∧ M.tip t ≠ 0#64 ∧
          (readLE heap (r 14) 1 = 0#64 → M.best t = M.best s))
  /-- `GetRole` of the `Chainstate`. -/
  roles : ∀ {s cs r m}, DriveReady p H M s r m → M.holds s cs m → r 10 = P.state →
    DriveDoes p lib H M s 2910948#64 r m [] [] (Unmoved M s cs)
  /-- `BlockConnected` reports a new block. -/
  tells : ∀ {s cs r m}, DriveReady p H M s r m → M.holds s cs m → r 10 = P.signals →
    DriveDoes p lib H M s 3157966#64 r m [] [] (Unmoved M s cs)
  /-- A counter of references goes down by one. The function returns the old value. -/
  gives : ∀ {s c cs r m}, DriveReady p H M s r m → M.holds s (c :: cs) m → r 10 = c + 48#64 →
    r 11 = 18446744073709551615#64 →
    DriveDoes p lib H M s 8744580#64 r m [] [] fun t q heap =>
      t = s ∧ (q 10 = 1#64 → M.dying s c cs heap) ∧ (q 10 ≠ 1#64 → M.holds s cs heap)
  /-- The record of the last reference has a table with the function that drops the block. -/
  dies : ∀ {s c cs m}, M.dying s c cs m → ∃ t d, NodeWord p (M.parts s) 8 c 8 ∧
    readLE m c 8 = t ∧ NodeWord p (M.parts s) 8 (t + 16#64) 8 ∧ readLE m (t + 16#64) 8 = d ∧
      d.toNat % 2 = 0
  /-- This function drops the block. -/
  disposes : ∀ {s c cs r m}, DriveReady p H M s r m → M.dying s c cs m → r 10 = c →
    DriveDoes p lib H M s (readLE m (readLE m c 8 + 16#64) 8) r m [] [] fun t _ heap =>
      t = s ∧ M.disposed s c cs heap
  /-- The counter of weak references goes down by one. -/
  weakens : ∀ {s c cs r m}, DriveReady p H M s r m → M.disposed s c cs m → r 10 = c + 52#64 →
    r 11 = 18446744073709551615#64 →
    DriveDoes p lib H M s 8744580#64 r m [] [] fun t q heap =>
      t = s ∧ (q 10 = 1#64 → M.last s c cs heap) ∧ (q 10 ≠ 1#64 → M.holds s cs heap)
  /-- The record has a table with the function that gives its memory back. -/
  ends : ∀ {s c cs m}, M.last s c cs m → ∃ t d, NodeWord p (M.parts s) 8 c 8 ∧
    readLE m c 8 = t ∧ NodeWord p (M.parts s) 8 (t + 24#64) 8 ∧ readLE m (t + 24#64) 8 = d ∧
      d.toNat % 2 = 0
  /-- This function gives the memory of the record back. -/
  destroys : ∀ {s c cs r m}, DriveReady p H M s r m → M.last s c cs m → r 10 = c →
    DriveDoes p lib H M s (readLE m (readLE m c 8 + 24#64) 8) r m [] [] (Unmoved M s cs)
  /-- `_M_release` gives one reference back. -/
  releases : ∀ {s c cs r m}, DriveReady p H M s r m → M.holds s (c :: cs) m → r 10 = c →
    DriveDoes p lib H M s 897296#64 r m [] [] (Unmoved M s cs)
  /-- `CChain::FindFork` finds the last common entry. -/
  forks : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.state + 88#64 →
    DriveDoes p lib H M s 3329234#64 r m [] [] (Unmoved M s [])
  /-- `ActiveChainstate` returns the chain state in use. -/
  active : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.chainman →
    DriveDoes p lib H M s 2910182#64 r m [] [] (Unmoved M s [])
  /-- The comparison of two entries by their work. -/
  compares : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m →
    DriveDoes p lib H M s 1173744#64 r m [] [] (Unmoved M s [])
  /-- `UpdatedBlockTip` reports the new tip. -/
  updates : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.signals →
    DriveDoes p lib H M s 3141516#64 r m [] [] (Unmoved M s [])
  /-- `ActiveTipChange` reports the new tip of the chain in use. -/
  changes : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.signals →
    DriveDoes p lib H M s 3161234#64 r m [] [] (Unmoved M s [])
  /-- The function `blockTip` of the node. The second byte of its result is one if the node
  stops. -/
  notifies : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.notices →
    DriveDoes p lib H M s P.notify r m [] [] fun t q heap =>
      ((q 10).extractLsb' 8 8 = 1#8 → M.stop s = true) ∧ Unmoved M s [] t q heap
  /-- `MaybeRebalanceCaches` changes the sizes of the caches. -/
  rebalances : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.chainman →
    DriveDoes p lib H M s 2979164#64 r m [] [] (Unmoved M s [])
  /-- The flag that asks the node to stop. -/
  interrupts : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.interrupt →
    DriveDoes p lib H M s 6413740#64 r m [] [] fun t q heap =>
      (q 10 ≠ 0#64 → M.stop s = true) ∧ Unmoved M s [] t q heap
  /-- The function that restarts the indexes. -/
  restarts : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m →
    r 10 = P.chainman + 1792#64 →
    DriveDoes p lib H M s (readLE m (P.chainman + 1816#64) 8) r m [] [] (Unmoved M s [])
  /-- `CheckBlockIndex` checks the block index. -/
  checks : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.chainman →
    DriveDoes p lib H M s 2912198#64 r m [] [] (Unmoved M s [])
  /-- `FlushStateToDisk` writes the state from time to time. It returns zero or one. -/
  flushes : ∀ {s r m}, DriveReady p H M s r m → M.holds s [] m → r 10 = P.state →
    r 11 = verdict → DriveDoes p lib H M s 2974060#64 r m [] [] fun t q heap =>
      (q 10 = 0#64 ∨ q 10 = 1#64) ∧ Unmoved M s [] t q heap

end BtcLean.Impl.ISA.RV64.Chain
