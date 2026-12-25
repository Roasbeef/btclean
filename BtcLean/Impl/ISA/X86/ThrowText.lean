import BtcLean.Impl.ISA.X86.CheckSigVectorStorage
import BtcLean.Impl.ISA.X86.ThrowArea
import BtcLean.Impl.ISA.X86.ThrowCall
import BtcLean.Impl.ISA.X86.ThrowTextCode
import BtcLean.Impl.ISA.X86.Throwing

/-!
  # The text of the error on x86-64

  Checked claims:
  * `textString`: after the call the string at the stack pointer holds the
    text of the error in a new block of 23 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs q back : Word} {mine : List (Word × Nat)} {k : Nat}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- The string and the stack below it. -/
def textSlots : List (Word × Nat) := [(18446744073709535224#64, 16416)]

/-- The stack that a function of the runtime uses if a function of 64 bytes
calls it. -/
theorem throwRange_text (s : ThrowService) (short : s.depth = 4096) :
    [throwRange s (q + 18446744073709551552#64)] = spots q [(18446744073709547448#64, 4096)] := by
  simp only [throwRange, short, spots, List.map_cons, List.map_nil, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  rfl

/-- The constructor of the string. -/
theorem textString (h : Throwing p H F lib S base) (ses : Session p H lib S base fs)
    (frame : StackFrame S 16392 80 q) (call : Calling q fs g m coreAMD64StringNewBase back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (at_ : u.regs 7 = q)
    (from_ : u.regs 6 = coreAMD64NumberTextBase) (work : HeapWork H S base u.mem mine (k + 1))
    (next : ∀ v buf, CallSite q fs g back v → readLE v.mem q 8 = buf →
      readLE v.mem (q + 8#64) 8 = word 22 → readLE v.mem (q + 16#64) 8 = word 22 →
      HeapWork H S base v.mem ((buf, 23) :: mine) k →
      HeapTrail H (spots q textSlots) u.mem v.mem [(buf, 23)] → Served p lib post v) :
    Served p lib post u := by
  have room : ThrowRoom p q := frame.room ses (by decide)
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  have code := h.linked
  have lit := (h.message work).read
  have inner : StackFrame S 4104 64 (q + 18446744073709551552#64) :=
    frame.callee (taken := 64) (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm)
      (by decide) (by decide) (by decide)
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  obtain ⟨-, t, path, ⟨m1, call1⟩, rdi, keep1, saved1, rbp1, twelve1, thirteen1, r14, r15⟩ :=
    textEnter (f := f) (code.work ses work) room top linkAt (ses.canary work) ses.tls
      (frame.guard ses) at_ from_ (by decide)
  have df1 := path.direction.trans df
  obtain ⟨work1, trail1⟩ := frame.stored (zs := textSlots) (start := m0) work .start keep1
    (by decide) (by decide)
  refine .code path (textLength h.cover ses inner (by decide) (by decide) call1 df1 (by decide)
    (rdi ▸ h.message work1) (by rw [rdi, numberText_length]; exact h.text.away)
    fun v site keep2 count => ?_)
  rw [throwRange_text .length rfl] at keep2
  rw [numberText_length] at count
  obtain ⟨work2, trail2⟩ := frame.stored work1 trail1 keep2 (by decide) (by decide)
  have saved2 := saved1.changes keep2 (spots_clear (o := 18446744073709551560#64) (n := 56)
    (by decide)) (by simp [textSaved])
  have kept2 := calleeSaved_all.mp site.kept
  obtain ⟨pc2, r2, f2, m2, fs2⟩ := v
  obtain ⟨pcE, top2, -, tls2, df2⟩ := site
  dsimp only at *
  subst pcE tls2
  obtain ⟨-, v, path3, ⟨m3, call3⟩, rdi3, rbx3, keep3, same3⟩ := textRequest (f := f2) (fs := fs2)
    (code.work ses work2) room top2 count
  obtain ⟨work3, trail3⟩ := frame.stored work2 trail2 keep3 (by decide) (by decide)
  have saved3 := saved2.changes keep3 (spots_clear (o := 18446744073709551560#64) (n := 56)
    (by decide)) (by simp [textSaved])
  have range4 : [callRange (q + 18446744073709551552#64)] =
      spots q [(18446744073709547448#64, 4096)] := by
    simp only [callRange, spots, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd]
  refine .code path3 (createBlock ses inner (by decide) (by decide) call3
    (path3.direction.trans df2) (by decide) work3 trail3 ⟨_, List.mem_singleton_self _, ?_⟩ rdi3
    (by decide) (by decide) fun w site4 nonnull keep4 work4 trail4 => ?_)
  · rw [callRange, BitVec.add_assoc]
    exact .offsets (by decide)
  rw [range4] at keep4
  have saved4 := frame.saved work3 saved3 keep4 (lo := 18446744073709551560#64) (n := 56)
    (by decide) (by decide) (by simp [textSaved])
  have kept4 := calleeSaved_all.mp site4.kept
  obtain ⟨pc4, r4, f4, m4, fs4⟩ := w
  obtain ⟨pcE, top4, -, tls4, df4⟩ := site4
  dsimp only at *
  subst pcE tls4
  simp only [List.forall_mem_cons] at same3
  obtain ⟨s5, s12, s13, s14, s15, -⟩ := same3
  obtain ⟨-, w, path5, ⟨m5, call5⟩, rdi5, rsi5, rdx5, keep5, first5, cap5, rbx5, same5⟩ := textCopy
    (f := f4) (fs := fs4) (code.work ses work4) room top4 rfl (kept4.1.trans rbx3)
      (kept4.2.1.trans (s5.trans (kept2.2.1.trans rbp1)))
      (kept4.2.2.1.trans (s12.trans (kept2.2.2.1.trans twelve1)))
  obtain ⟨work5, trail5⟩ := frame.stored work4 trail4 keep5 (by decide) (by decide)
  have saved5 := saved4.changes keep5 (spots_clear (o := 18446744073709551560#64) (n := 56)
    (by decide)) (by simp [textSaved])
  have own : (r4 0, 23) ∈ (r4 0, 23) :: mine := List.mem_cons_self
  refine .code path5 (copyText h.cover ses inner (by decide) (by decide) call5
    (path5.direction.trans df4) (by decide) work5 (by decide) rdi5 rsi5 rdx5
    ⟨_, own, .head (by decide)⟩ (by simpa using h.text.read.field 0 22 (by decide))
    (h.text.away.mono_right (.head (by decide))) (h.text.owned.head 22 (by decide))
    fun x site6 keep6 _ work6 => ?_)
  have range6 := throwRange_text (q := q) .copy rfl
  simp only [spots, List.map_cons, List.map_nil, List.cons.injEq, and_true] at range6
  rw [range6] at keep6
  have awayB : Apart (r4 0, 23) S := work6.away _ own
  have clear6 (o : Word) (n : Nat) (fit : (o + 16392#64).toNat + n ≤ 16472)
      (gap : SlotsApart (18446744073709547448#64, 4096) (o, n)) :
      Clear [(r4 0, 22), (q + 18446744073709547448#64, 4096)] (q + o) n :=
    Clear.apart (r := (q + o, n)) (List.forall_mem_cons.mpr
      ⟨(awayB.mono (.head (by decide))).mono_right (frame.slot o n fit),
        List.forall_mem_singleton.mpr gap.spots⟩)
  have trail6 := trail5.changes keep6 (List.forall_mem_cons.mpr
    ⟨work5.owned (r := (r4 0, 22)) ⟨_, List.mem_cons_of_mem _ own, .head (by decide)⟩,
      List.forall_mem_singleton.mpr (work5.owned (r := (q + 18446744073709547448#64, 4096))
        ⟨S, List.mem_cons_self, frame.slot _ _ (by decide)⟩)⟩) (List.forall_mem_cons.mpr
    ⟨⟨(r4 0, 23), by simp, .head (by decide)⟩, List.forall_mem_singleton.mpr
      ⟨(q + 18446744073709535224#64, 16416), by simp [textSlots, spots], .offsets (by decide)⟩⟩)
  have saved6 := saved5.changes keep6 (clear6 18446744073709551560#64 56 (by decide) (by decide))
    (by simp [textSaved])
  have first6 : readLE x.mem q 8 = r4 0 := by
    simpa [first5] using keep6.read (clear6 0 8 (by decide) (by decide))
  have cap6 := (keep6.read (clear6 16#64 8 (by decide) (by decide))).trans cap5
  have kept6 := calleeSaved_all.mp site6.kept
  obtain ⟨pc6, r6, f6, m6, fs6⟩ := x
  obtain ⟨pcE, top6, -, tls6, df6⟩ := site6
  dsimp only at *
  subst pcE tls6
  simp only [List.forall_mem_cons] at same5
  obtain ⟨t5, -, t14, t15, -⟩ := same5
  have end_ : Part (r4 0 + 22#64, 1) (r4 0, 23) :=
    .at_ (s := (r4 0, 23)) 22#64 1 (show (22#64 : Word).toNat + 1 ≤ 23 by decide)
  have low : Apart (r4 0 + 22#64, 1) S := awayB.mono end_
  have at5 : r6 5 = q := kept6.2.1.trans (t5.trans (kept4.2.1.trans (s5.trans
    (kept2.2.1.trans rbp1))))
  obtain ⟨-, x, path7, pc7, top7, regs7, tls7, mem7⟩ := textLeave (f := f6) (g := r) (fs := fs6)
    (code.work ses work6) room top6 (kept6.1.trans rbx5) at5 user first6
    (ses.writable work6 (r := (r4 0 + 22#64, 1)) ⟨_, List.mem_cons_of_mem _ own,
      end_⟩ (show 1 < 2 ^ 47 by decide))
    (ses.canary work6) ses.tls (frame.guard ses) (low.mono_right frame.inside).reads
    ((work6.foreign (r := (fs6 + 40#64, 8)) ses.guard own).mono end_).reads saved6
    (kept6.2.2.2.2.1.trans (t14.trans (kept4.2.2.2.2.1.trans (s14.trans
      (kept2.2.2.2.2.1.trans r14)))))
    (kept6.2.2.2.2.2.trans (t15.trans (kept4.2.2.2.2.2.trans (s15.trans
      (kept2.2.2.2.2.2.trans r15)))))
  have clear7 (o : Word) (n : Nat) (fit : (o + 16392#64).toNat + n ≤ 16472) :
      Clear [(r4 0 + 22#64, 1)] (q + o) n := Clear.apart (r := (q + o, n))
    (List.forall_mem_singleton.mpr (low.mono_right (frame.slot o n fit)))
  have one : Changes (spots q [(8#64, 8)]) m6 (storeLE 8 m6 (q + 8#64) 22) := storeLE_changes
  have two : Changes [(r4 0 + 22#64, 1)] (storeLE 8 m6 (q + 8#64) 22) x.mem := by
    rw [mem7]
    exact storeLE_changes
  obtain ⟨work7, trail7⟩ := frame.stored work6 trail6 one (by decide) (by decide)
  have part : ∀ r ∈ [(r4 0 + 22#64, 1)], ∃ z ∈ S :: (r4 0, 23) :: mine, Part r z :=
    List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ own, end_⟩
  have read7 (o : Word) (fit : (o + 16392#64).toNat + 8 ≤ 16472) :=
    two.read (clear7 o 8 fit)
  refine .code path7 (next x (r4 0) ⟨pc7, top7, fun j mem => (regs7 j mem).trans (kept j mem),
    tls7, path7.direction.trans df6⟩ ?_ ?_ ?_ (work7.changes two part) (trail7.changes two
      (fun r mem => work7.owned (part r mem)) (List.forall_mem_singleton.mpr
        ⟨(r4 0, 23), by simp, end_⟩)))
  · have first7 := (read7 0#64 (by decide)).trans (one.read (spots_clear (by decide)))
    rw [BitVec.add_zero] at first7
    exact first7.trans first6
  · exact (read7 _ (by decide)).trans (StackReads.eight _ _ _)
  · exact (read7 _ (by decide)).trans ((one.read (spots_clear (by decide))).trans cap6)

end BtcLean.Impl.ISA.X86.Interpreter
