import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Invalid
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Regs
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Desk

/-!
  # The rejection of a chain without enough work in `AcceptBlockHeader` of Core on RV64

  The compiler put the code of `BlockValidationState::Invalid` into the function here.

  Checked claims:
  * `reject_work`: the state is rejected with `BLOCK_HEADER_LOW_WORK`.
  * `refuse_work`: this also holds if the function writes a message first.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log code : Word}
  {R : List (Word × Nat)} {d cost : Nat} {s t y z : Text} {r w u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The strings are in the state. The function stores the mode of the state. -/
private theorem reject_mode (now : Inside p lib H cell x R d [t, s, z, y] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R)
    (record : Recording p H R (r 12) code d [t, s, z, y] m heap) (y1 : y.at_ = r 2 - 184#64)
    (z1 : z.at_ = r 2 - 152#64) (s1 : s.at_ = r 12 + 8#64) (t1 : t.at_ = r 12 + 40#64)
    (regs : Dropping cell r w) (w9 : w 9 = r 12) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 306#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) (Refused p lib H cell R d r code m)) := by
  obtain ⟨w2, w24, kept, w19, w20⟩ := regs
  have stack := site.stack
  have desk := site.desk all verdict
  have stateGap := site.stateGap
  have state := desk.state
  have mode := record.mode
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_run code' 318
  refine leads_pause (known := fun out => Changes [(r 12, 4)] heap out ∧
    readLE out (r 12) 4 = 1#64) ⟨by region, ContextHeader.stored _ (v := 1#64) (by decide)⟩ ?_
  rintro h6 ⟨stores, mode⟩
  have result : readLE h6 (r 12 + 4#64) 4 = code := by
    have := record.result
    rv_fact
  have step6 : Since H [] [(r 12, 4)] 0 heap h6 := .changes stores (by
    simpa using (record.texts.step.owned desk.stateTaken).head 4 (by decide))
  have now := now.step site step6 (changes_frozen stores (by simpa using by region)) (by simp) (by
    simpa using ⟨by region, by region⟩)
    (record.texts.quiet step6 (List.forall_mem_singleton.mpr ⟨_, verdict, by region⟩) (by
      simpa [y1, z1, s1, t1] using ⟨(by region : Apart (r 12, 4) (r 12 + 40#64, 32)),
        (by region : Apart (r 12, 4) (r 12 + 8#64, 32)), by region, by region⟩)) (by
    simpa [y1, z1, s1, t1] using ⟨.inr (.inr (.inr rfl)), .inr (.inr (.inl rfl)),
      .inr (.inl rfl), .inl rfl⟩)
  exact refuse_first (us := [t, s]) (vs := []) now site cover all rfl z1 y1 s1 t1 mode
    result
    ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The function stores the code and copies the two strings into the state. -/
theorem reject_work (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 4 ≤ cost) (regs : Rejecting cell r w) (w19 : w 19 = r 2 - 152#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 242#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 4) r 10#64 m)) := by
  obtain ⟨w2, w24, kept, w9⟩ := regs
  have stack := site.stack
  have desk := site.desk all verdict
  have low : r 2 - 544#64 - 4272#64 = r 2 - 4816#64 := by
    rw [BitVec.sub_sub]
    rfl
  have stateGap := site.stateGap
  have state := desk.state
  have empty := now.frame.code.empty.text 0 0 (by decide) (b := 0xae12e8#64) rfl (by decide)
    (by decide)
  have one := now.frame.code.texts.text 488 20 (by decide) (b := 0x939c90#64) rfl (by decide)
    (by decide)
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (desk.reason (cell := cell) now.texts now.frame.host now.frame.code.checks.text
    cover.header.heaps cover.header.texts one (by decide) (now.room site 1 (by omega)))
    with q out same keeps ⟨step, y, y1, ys, texts⟩
  rw [below, low] at step
  have now := now.step site step same (by simp) (by
    simpa using ⟨⟨by region, by region⟩, by region, by region⟩) texts (by simpa using .inl y1)
  have fresh := fresh.since step (by simpa using ⟨by region, by region⟩)
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (desk.message (cell := cell) now.texts y1 now.frame.host now.frame.code.checks.text
    cover.header.heaps cover.header.texts empty (by decide) (now.room site 1 (by omega)))
    with q2 out2 same2 keeps2 ⟨step2, z, z1, zs, texts⟩
  rw [below, low] at step2
  have now := now.step site step2 same2 (by simp) (by
    simpa using ⟨⟨by region, by region⟩, by region, by region⟩) texts
    (by simpa [y1] using ⟨.inr (.inl z1), .inl rfl⟩)
  have fresh := fresh.since step2 (by simpa using ⟨by region, by region⟩)
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 12 + 4#64, 4)] out2 out ∧
    readLE out (r 12 + 4#64) 4 = 10#64)
    ⟨by region, ContextHeader.stored _ (v := 10#64) (by decide)⟩ ?_
  rintro h3 ⟨stores, code3⟩
  have step3 : Since H [] [(r 12 + 4#64, 4)] 0 out2 h3 := .changes stores (by
    simpa using fresh.taken.field 4 4 (by decide))
  obtain ⟨record, reason, message⟩ := desk.stored now.texts y1 z1 fresh stores code3
  have now := now.step site step3 (changes_frozen stores (by simpa using by region)) (by simp) (by
    simpa using ⟨by region, by region⟩) record.texts
    (by simpa [y1, z1] using ⟨.inr (.inl rfl), .inl rfl⟩)
  have before := fresh.message
  have taken : H.Owned h3 (r 12 + 40#64) 8 :=
    (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
  rv_heap (desk.reasonCopied (cell := cell) record y1 z1 (by omega) reason now.frame.host
    now.frame.code.checks.text cover.header.heaps (now.room site 1 (by omega)))
    with q4 out4 same4 keeps4 ⟨step4, u, u1, us, record⟩
  rw [below, low] at step4
  have kept4 := step4.copy taken (by simpa using ⟨by region, by region⟩)
  have message : readLE out4 (r 12 + 40#64) 8 = r 12 + 56#64 := by rv_fact
  have now := now.step site step4 same4 (by simp) (by
    simpa using ⟨⟨by region, by region⟩, by region, by region⟩) record.texts
    (by simpa [y1, z1, u1] using ⟨.inr (.inr (.inl rfl)), .inr (.inl rfl), .inl rfl⟩)
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (desk.messageCopied (cell := cell) record y1 z1 u1 (by omega) message now.frame.host
    now.frame.code.checks.text cover.header.heaps (now.room site 1 (by omega)))
    with q5 out5 same5 keeps5 ⟨step5, v, v1, vs, record⟩
  rw [below, low] at step5
  have now := now.step site step5 same5 (by simp) (by
    simpa using ⟨⟨by region, by region⟩, by region, by region⟩) record.texts
    (by simpa [y1, z1, u1, v1] using ⟨.inr (.inr (.inr rfl)), .inr (.inr (.inl rfl)),
      .inr (.inl rfl), .inl rfl⟩)
  exact reject_mode now site cover all verdict record y1 z1 u1 v1
    ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact, by rv_fact⟩ (by rv_fact)

set_option maxRecDepth 65536 in
/-- The caller did not see enough work. The function rejects the header without a new entry. -/
theorem refuse_work (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 20 ≤ cost) (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 212#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 20) r 10#64 m)) := by
  obtain ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  ask_log now site cover all code' out2 stay
  have fresh := now.fresh site fresh stay
  have own := site.slot (.inr (.inl rfl))
  rv_run code'
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact reject_work (now.less (e := d + 16) (by omega)) site cover all verdict fresh (by omega)
      ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact)
  rv_run code'
  refine leads_pause (known := fun out => Changes [spare r] out2 out ∧
    readLE out (r 2 - 312#64) 8 = 17#64 ∧ readLE out (r 2 - 304#64) 8 = 0x937950#64 ∧
    readLE out (r 2 - 296#64) 8 = 14#64 ∧ readLE out (r 2 - 288#64) 8 = 0x936ab0#64)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro heap3 ⟨stores, l1, l2, l3, l4⟩
  obtain ⟨_, now, stay⟩ := now.args site all stores
  have fresh := now.fresh site fresh stay
  rv_heap (now.hashText site cover all (by omega) (.inr rfl) (by simp)
    (a := r 2 - 216#64) (by region) (w11 := by rv_fact))
    with q3 out3 same3 keeps3 ⟨stay3, keep3, t, t1, small, next⟩
  have now := next same3
  have fresh := now.fresh site fresh stay3
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  refine leads_pause (known := fun out => Changes [spare r] out3 out ∧
    readLE out (r 2 - 544#64) 8 = 0x937950#64 ∧ readLE out (r 2 - 536#64) 8 = r 2 - 152#64)
    ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro heap4 ⟨stores, k1, k2⟩
  obtain ⟨_, now, stay⟩ := now.args site all stores
  have fresh := now.fresh site fresh stay
  rv_heap (now.tellNamed site cover all (by omega) (.head _) small t1 ⟨by rv_fact, by rv_fact,
    by rv_fact, by rv_fact⟩ (.inr (by rv_fact)) k1 k2) with q4 out4 same4 keeps4 ⟨next4, stay4⟩
  have now := next4 same4
  have fresh := now.fresh site fresh stay4
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.drop (us := []) site cover all t1) with q5 out5 same5 keeps5 ⟨next5, stay5⟩
  have now := next5 same5
  have fresh := now.fresh site fresh stay5
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code' 242
  exact reject_work (now.less (e := d + 16) (by omega)) site cover all verdict fresh (by omega)
    ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
