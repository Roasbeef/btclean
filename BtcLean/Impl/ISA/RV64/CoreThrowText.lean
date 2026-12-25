import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreThrowArea
import BtcLean.Impl.ISA.RV64.CoreThrowCall
import BtcLean.Impl.ISA.RV64.CoreThrowTextCode
import BtcLean.Impl.ISA.RV64.CoreThrowing
import BtcLean.Impl.ISA.RV64.CoreVectorStorage

/-!
  # The text of the error on RV64

  Checked claims:
  * `textString`: after the call the string in the frame holds the text of
    the error in a new block of 23 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell q back : Word} {mine : List (Word × Nat)} {k : Nat}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- The string and the stack below it. -/
def textSlots : List (Word × Nat) := [(18446744073709535232#64, 16424)]

/-- The stack that strlen uses if a function of 64 bytes calls it. -/
theorem throwRange_text : [throwRange .length (q + 18446744073709551552#64)] =
    spots q [(18446744073709547456#64, 4096)] := by
  simp only [throwRange, ThrowService.depth, spots, List.map_cons, List.map_nil,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The stack that a storage function uses in the same place. -/
theorem callRange_text : [callRange (q + 18446744073709551552#64)] =
    spots q [(18446744073709547456#64, 4096)] := by
  simp only [callRange, spots, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd]

/-- The constructor of the string. -/
theorem textString (h : Throwing p H F lib S base) (ses : Session p H lib S base cell)
    (frame : StackFrame S 16384 80 q) (call : Calling q g m coreRV64StringNewBase back u)
    (even : back.toNat % 2 = 0) (at_ : u.regs 10 = q + 8#64)
    (from_ : u.regs 11 = coreRV64NumberTextBase) (work : HeapWork H S base u.mem mine (k + 1))
    (next : ∀ v buf, CallSite q g back v → readLE v.mem (q + 8#64) 8 = buf →
      readLE v.mem (q + 16#64) 8 = word 22 → readLE v.mem (q + 24#64) 8 = word 22 →
      HeapWork H S base v.mem ((buf, 23) :: mine) k →
      HeapTrail H (spots q textSlots) u.mem v.mem [(buf, 23)] → Served p lib post v) :
    Served p lib post u := by
  have room : ThrowRoom p q := frame.room ses
  have code := h.linked
  have lit := (h.message work).read
  have inner : StackFrame S 4096 64 (q + 18446744073709551552#64) :=
    frame.callee (taken := 64) (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm)
      (by decide) (by decide) (by decide)
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, -, link, top, kept⟩ := call
  dsimp only at *
  obtain ⟨t, path, pc1, link1, top1, arg1, keep1, saved1, a9, a19, a18, a20, same1⟩ :=
    textEnter (code.work ses work) room (frame.seen ses work) top link at_ from_ (by decide)
  obtain ⟨work1, trail1⟩ := frame.stored (zs := textSlots) (start := m0) work .start keep1
    (by decide) (by decide)
  refine .code path (textLength h.cover ses inner (by decide) (by decide)
    ⟨pc1, rfl, link1, top1, fun _ _ => rfl⟩ (by decide) (arg1 ▸ h.message work1)
    (by rw [arg1, numberText_length]; exact h.text.away) fun v site keep2 count => ?_)
  rw [throwRange_text] at keep2
  rw [numberText_length] at count
  obtain ⟨work2, trail2⟩ := frame.stored work1 trail1 keep2 (by decide) (by decide)
  have saved2 := saved1.changes keep2 (spots_clear (o := 18446744073709551560#64) (n := 56)
    (by decide)) (by simp [textSaved])
  obtain ⟨pc2, r2, m2⟩ := v
  obtain ⟨pcE, top2, kept2⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨v, path3, pc3, link3, mem3, count3, a8, same3⟩ := textRequest
    (code.work ses work2) count
  have kept2 := saved_all.mp kept2
  simp only [textHeld, List.forall_mem_cons] at same3
  obtain ⟨s2, s9, s18, s19, s20, s3, s4, s21, s22, s23, s24, s25, s26, s27, -⟩ := same3
  refine .code path3 (createBlock ses inner (by decide)
    ⟨pc3, rfl, link3, s2.trans top2, fun _ _ => rfl⟩ (by decide) (mem3 ▸ work2) (mem3 ▸ trail2)
    ⟨_, List.mem_singleton_self _, ?_⟩ count3 (by decide) (by decide)
    fun w site4 nonnull keep4 work4 trail4 => ?_)
  · rw [callRange, BitVec.add_assoc]
    exact .offsets (by decide)
  rw [callRange_text, mem3] at keep4
  have saved4 := frame.saved work2 saved2 keep4 (lo := 18446744073709551560#64) (n := 56)
    (by decide) (by decide) (by simp [textSaved])
  obtain ⟨pc4, r4, m4⟩ := w
  obtain ⟨pcE, top4, kept4⟩ := site4
  dsimp only at *
  subst pcE
  have kept4 := saved_all.mp kept4
  obtain ⟨w, path5, pc5, link5, dst5, src5, count5, keep5, first5, cap5, same5⟩ := textCopy
    (code.work ses work4) room rfl (kept4.2.2.1.trans a8)
    (kept4.2.2.2.1.trans (s9.trans (kept2.2.2.2.1.trans a9)))
    (kept4.2.2.2.2.2.1.trans (s19.trans (kept2.2.2.2.2.2.1.trans a19)))
  simp only [textHeld, List.forall_mem_cons] at same5
  obtain ⟨t2, t8, t9, t19, t20, t3, t4, t21, t22, t23, t24, t25, t26, t27, -⟩ := same5
  obtain ⟨work5, trail5⟩ := frame.stored (zs := textSlots) work4 trail4 keep5 (by decide)
    (by decide)
  have saved5 := saved4.changes keep5 (spots_clear (o := 18446744073709551560#64) (n := 56)
    (by decide)) (by simp [textSaved])
  have own : (r4 10, 23) ∈ (r4 10, 23) :: mine := List.mem_cons_self
  refine .code path5 (copyText ses inner (by decide) ⟨pc5, rfl, link5, t2.trans top4,
    fun _ _ => rfl⟩ (by decide) work5 (by decide) dst5 src5 count5 ⟨_, own, .head (by decide)⟩
    (by simpa using h.text.read.field 0 22 (by decide)) (h.text.away.mono_right (.head (by decide)))
    (h.text.owned.head 22 (by decide)) fun x site6 keep6 _ work6 => ?_)
  have range6 := callRange_text (q := q)
  simp only [spots, List.map_cons, List.map_nil, List.cons.injEq, and_true] at range6
  rw [range6] at keep6
  have awayB : Apart (r4 10, 23) S := work6.away _ own
  have clear6 (o : Word) (n : Nat) (fit : (o + 16384#64).toNat + n ≤ 16464)
      (gap : SlotsApart (18446744073709547456#64, 4096) (o, n)) :
      Clear [(r4 10, 22), (q + 18446744073709547456#64, 4096)] (q + o) n :=
    Clear.apart (r := (q + o, n)) (List.forall_mem_cons.mpr
      ⟨(awayB.mono (.head (by decide))).mono_right (frame.slot o n fit),
        List.forall_mem_singleton.mpr gap.spots⟩)
  have trail6 := trail5.changes keep6 (List.forall_mem_cons.mpr
    ⟨work5.owned (r := (r4 10, 22)) ⟨_, List.mem_cons_of_mem _ own, .head (by decide)⟩,
      List.forall_mem_singleton.mpr (work5.owned (r := (q + 18446744073709547456#64, 4096))
        ⟨S, List.mem_cons_self, frame.slot _ _ (by decide)⟩)⟩) (List.forall_mem_cons.mpr
    ⟨⟨(r4 10, 23), by simp, .head (by decide)⟩, List.forall_mem_singleton.mpr
      ⟨(q + 18446744073709535232#64, 16424), by simp [textSlots, spots], .offsets (by decide)⟩⟩)
  have saved6 := saved5.changes keep6 (clear6 18446744073709551560#64 56 (by decide) (by decide))
    (by simp [textSaved])
  have first6 := (keep6.read (clear6 8#64 8 (by decide) (by decide))).trans first5
  have cap6 := (keep6.read (clear6 24#64 8 (by decide) (by decide))).trans cap5
  obtain ⟨pc6, r6, m6⟩ := x
  obtain ⟨pcE, top6, kept6⟩ := site6
  dsimp only at *
  subst pcE
  have kept6 := saved_all.mp kept6
  have end_ : Part (r4 10 + 22#64, 1) (r4 10, 23) :=
    .at_ (s := (r4 10, 23)) 22#64 1 (show (22#64 : Word).toNat + 1 ≤ 23 by decide)
  have low : Apart (r4 10 + 22#64, 1) S := awayB.mono end_
  have held6 : ∀ j ∈ textHeld, r6 j = r j := by
    simp only [textHeld, List.forall_mem_cons] at same1 ⊢
    simp [kept6, t3, t4, t21, t22, t23, t24, t25, t26, t27, kept4, s3, s4, s21, s22, s23, s24, s25,
      s26, s27, kept2, same1]
  obtain ⟨x, path7, pc7, top7, regs7, mem7⟩ := textLeave (g := r) (code.work ses work6) room
    (frame.seen ses work6) top6 (kept6.2.2.1.trans (t8.trans (kept4.2.2.1.trans a8)))
    (kept6.2.2.2.1.trans (t9.trans (kept4.2.2.2.1.trans (s9.trans (kept2.2.2.2.1.trans a9)))))
    (kept6.2.2.2.2.2.2.1.trans (t20.trans (kept4.2.2.2.2.2.2.1.trans (s20.trans
      (kept2.2.2.2.2.2.2.1.trans a20))))) even first6
    (ses.writable work6 (r := (r4 10 + 22#64, 1)) ⟨_, List.mem_cons_of_mem _ own, end_⟩)
    (low.mono_right frame.inside).reads
    ((work6.foreign (r := (cell, 8)) ses.guard own).mono end_).reads saved6 held6
  have clear7 (o : Word) (n : Nat) (fit : (o + 16384#64).toNat + n ≤ 16464) :
      Clear [(r4 10 + 22#64, 1)] (q + o) n := Clear.apart (r := (q + o, n))
    (List.forall_mem_singleton.mpr (low.mono_right (frame.slot o n fit)))
  have one : Changes (spots q [(16#64, 8)]) m6 (storeLE 8 m6 (q + 16#64) 22) := storeLE_changes
  have two : Changes [(r4 10 + 22#64, 1)] (storeLE 8 m6 (q + 16#64) 22) x.mem := by
    rw [mem7]
    exact storeLE_changes
  obtain ⟨work7, trail7⟩ := frame.stored work6 trail6 one (by decide) (by decide)
  have part : ∀ r ∈ [(r4 10 + 22#64, 1)], ∃ z ∈ S :: (r4 10, 23) :: mine, Part r z :=
    List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ own, end_⟩
  have read7 (o : Word) (fit : (o + 16384#64).toNat + 8 ≤ 16464) :=
    two.read (clear7 o 8 fit)
  exact .code path7 (next x (r4 10) ⟨pc7, top7, fun j mem => (regs7 j mem).trans (kept j mem)⟩
    ((read7 _ (by decide)).trans ((one.read (spots_clear (by decide))).trans first6))
    ((read7 _ (by decide)).trans (X86.StackReads.eight _ _ _))
    ((read7 _ (by decide)).trans ((one.read (spots_clear (by decide))).trans cap6))
    (work7.changes two part) (trail7.changes two (fun r mem => work7.owned (part r mem))
      (List.forall_mem_singleton.mpr ⟨(r4 10, 23), by simp, end_⟩)))

end BtcLean.Impl.ISA.RV64.CoreSpend
