import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.RV64.Chain.Tip.FailParts

/-!
  # The lock of the logger in Core's `ConnectTip` on RV64

  Checked claims:
  * `leads_applyLogger`: the program takes the lock of the logger, tests whether there is a log and
    releases the lock. With a log it goes on to write the message, and without one it skips this.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e t code : Word}
  {c k z n : Nat} {m0 m mid : Memory} {r u : Nat → Word} {i : Stage} {V W : ChainView}
  {R ts us own : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program takes the lock of the logger, tests whether there is a log and releases the lock. -/
theorem leads_applyLogger
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W own n mid)
    (later : Later p m0 mid) (regs : FailRegs r t cell u) (u10 : u 10 = T.logger)
    (enough : n + 2 * c ≤ applyRoom c z)
    (next : ∀ q heap, FailRegs r t cell q → q 9 = u 9 → q 20 = u 20 → q 22 = u 22 →
      ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W own (n + 2 * c) heap →
        RangesKept H own mid heap → Later p m0 heap →
          Leads p lib ⟨coreRV64ConnectTipBase + 556#64, q, heap⟩ post ∧
            Leads p lib ⟨coreRV64ConnectTipBase + 950#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ConnectTipBase + 498#64, u, mid⟩ post := by
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨u2, u18, u25, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have threads := entry.threads.1.shown
  have many : readLE mid 13659328#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  obtain ⟨take, even, slot, value, takes⟩ := entry.logs.takes
  have takeShown := slot.shown
  have takeValue : readLE mid 13656552#64 8 = take :=
    (slot.first later 8 (Nat.le_refl 8)).trans value
  rv_run code'
  rw [ite_eq_right many]
  rv_run code'
  rw [even_target take even]
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 522#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => takes ready (by rv_fact))
      fun q heap q2 saves free state kept' _ later => ?_
  have code' := (entry.act.frozen later) .connectTip
  have ⟨⟨_, _, _, run⟩, _⟩ := id state
  have ⟨one, two, three⟩ := entry.logs.fields run.run.node
  have oneShown := one
  have twoShown := two
  have threeShown := three
  have again : readLE heap 13659328#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  obtain ⟨leave, odd, place, content, leaves⟩ := entry.logs.leaves
  have leaveShown := place.shown
  have leaveValue : readLE heap 13653352#64 8 = leave :=
    (place.first later 8 (Nat.le_refl 8)).trans content
  have release : ∀ (v : Nat → Word) (ret next_ : Word), v 2 = r 2 - 1760#64 → v 1 = ret →
      ret.toNat % 2 = 0 → v 10 = T.logger → Keeps [9, 18, 20, 22, 25, 3, 4] v u →
        (∀ q heap, FailRegs r t cell q → q 9 = u 9 → q 20 = u 20 → q 22 = u 22 →
          ApplyState p lib H C K T cell r m V R ts i 1#64 code us f W own (n + 2 * c) heap →
            RangesKept H own mid heap → Later p m0 heap → Leads p lib ⟨ret, q, heap⟩ post) →
          Leads p lib ⟨leave, v, heap⟩ post := by
    intro v ret next_ v2 v1 even v10 same goes
    refine leads_applyBare entry (ret := ret) state v2 v1 even (by omega)
      (fun _ _ _ ready => leaves ready v10) fun q fin q2 saves _ state still _ later => ?_
    exact goes q fin ⟨q2, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact)
      (by rv_fact) (by rwa [show n + c + c = n + 2 * c by omega] at state) (kept'.trans still)
        later
  have both (v : Nat → Word) (same : Keeps [9, 18, 20, 22, 25, 3, 4] v u)
      (top : v 2 = r 2 - 1760#64) (who : v 8 = T.logger)
      (threaded : v 21 = readLE mid 13659328#64 8) :
      Leads p lib ⟨coreRV64ConnectTipBase + 540#64, v, heap⟩ post ∧
        Leads p lib ⟨coreRV64ConnectTipBase + 2440#64, v, heap⟩ post := by
    constructor
    · rv_run code'
      rw [ite_eq_right many]
      rv_run code'
      rw [even_target leave odd]
      refine release _ _ (coreRV64ConnectTipBase + 556#64) (by rv_fact) (by rv_fact; rfl)
        (by decide) (by rv_fact) (by rv_keeps)
          fun q fin regs one two three state still later =>
            (next q fin regs one two three state still later).1
    · rv_run code'
      rw [ite_eq_right many]
      rv_run code'
      rw [even_target leave odd]
      refine release _ _ (coreRV64ConnectTipBase + 2456#64) (by rv_fact) (by rv_fact; rfl)
        (by decide) (by rv_fact) (by rv_keeps)
          fun q fin regs one two three state still later => ?_
      have ⟨v2, _, _, _⟩ := regs
      have code' := (entry.act.frozen later) .connectTip
      rv_run code' 950
      exact (next q fin regs one two three state still later).2
  have q8 : q 8 = T.logger := by rv_fact
  have q21 : q 21 = readLE mid 13659328#64 8 := by rv_fact
  have q20 : Keeps [9, 18, 20, 22, 25, 3, 4] q u := by rv_keeps
  rv_run code'
  rv_run code'
  by_cases first : readLE heap (T.logger + 72#64) 1 = 0#64
  swap
  · rw [ite_eq_right first]
    exact (both _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)).1
  rw [ite_eq_left first]
  rv_run code'
  by_cases second : readLE heap (T.logger + 200#64) 1 = 0#64
  swap
  · rw [ite_eq_right second]
    exact (both _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)).1
  rw [ite_eq_left second]
  rv_run code'
  by_cases third : readLE heap (T.logger + 201#64) 1 = 0#64
  swap
  · rw [ite_eq_right third]
    exact (both _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)).1
  rw [ite_eq_left third]
  rv_run code'
  by_cases fourth : readLE heap (T.logger + 176#64) 8 = T.logger + 176#64
  swap
  · rw [ite_eq_right fourth]
    exact (both _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)).1
  rw [ite_eq_left fourth]
  change Leads p lib ⟨coreRV64ConnectTipBase + 2440#64, _, heap⟩ post
  exact (both _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)).2

end BtcLean.Impl.ISA.RV64.Chain
