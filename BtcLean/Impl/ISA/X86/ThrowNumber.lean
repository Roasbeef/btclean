import BtcLean.Impl.ISA.X86.CheckSigOperand
import BtcLean.Impl.ISA.X86.ThrowRaise

/-!
  # A number that is too long throws on x86-64

  Checked claims:
  * `numberThrows`: if an element has more bytes than the limit, the
    constructor of `CScriptNum` does not return to its caller. Control goes
    to the catch block of EvalScript with the registers of the call. All
    blocks of the exception are released or belong to the runtime.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs q vec ptr : Word} {mine : List (Word × Nat)} {k limit o : Nat}
  {g : Nat → Word} {u : State} {post : State → Prop} {bytes : List UInt8}

/-- The stack that a function of the runtime uses if the constructor calls
it. -/
theorem throwRange_number (s : ThrowService) (short : s.depth = 4096) :
    [throwRange s q] = spots q [(18446744073709547512#64, 4096)] := by
  simp only [throwRange, short, spots, List.map_cons, List.map_nil, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  rfl

/-- The constructor throws. -/
theorem numberThrows (h : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (ses : Session p H lib S base fs) (frame : StackFrame S 16392 80 q) (mem : o ∈ numberCalls)
    (call : Calling (q + 80#64) fs g m coreAMD64ReadNumberBase
      (coreAMD64EvalScriptBase + word o) u) (df : u.directionFlag = false)
    (element : CheckSig.Operand p H S u.mem vec ptr bytes) (from_ : u.regs 6 = vec)
    (largest : u.regs 1 = word limit) (long : limit < bytes.length)
    (work : HeapWork H S base u.mem mine (k + 3))
    (next : ∀ v, CallSite (q + 80#64) fs g (coreAMD64EvalScriptBase + 23547) v →
      F.raised v.mem (v.regs 0) → H.Keeps (spots q throwSlots) u.mem v.mem →
      HeapWork H S base v.mem mine k → Served p lib post v) : Served p lib post u := by
  have room : ThrowRoom p q := frame.room ses (by decide)
  have linkAt := call.link
  have at72 : q + 80#64 - 8 = q + 72#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  rw [call.top, at72] at linkAt
  have small := element.small
  have scratch : ∃ r ∈ spots q throwSlots, Part (q + 18446744073709547512#64, 4096) r :=
    ⟨_, List.mem_singleton_self _, .offsets (by decide)⟩
  have range (s : ThrowService) (short : s.depth = 4096) :
      throwRange s q = (q + 18446744073709547512#64, 4096) := by
    simpa [spots] using throwRange_number (q := q) s short
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  dsimp only at *
  rw [at72] at top
  -- the size test
  obtain ⟨-, t, path, ⟨m1, call1⟩, rdi1, rbx1, keep1, saved1, same1⟩ := numberLong (f := f)
    (helpers.work ses work) room top linkAt (ses.canary work) ses.tls (frame.guard ses) from_
    largest element.read (element.away.mono frame.inside).reads element.first element.last long
    (by omega)
  obtain ⟨work1, trail1⟩ := frame.stored (zs := throwSlots) (start := m0) work .start keep1
    (by decide) (by decide)
  refine .code path (newException h.cover ses frame (by decide) (by decide) call1
    (path.direction.trans df) (by decide) rdi1 work1 trail1
    (by rw [range .allocate rfl]; exact scratch) fun v site2 keep2 work2 trail2 => ?_)
  rw [throwRange_number .allocate rfl] at keep2
  have saved2 := frame.saved work1 saved1 keep2 (lo := 48#64) (n := 32) (by decide) (by decide)
    (by simp [throwSaved])
  have kept2 := calleeSaved_all.mp site2.kept
  obtain ⟨pc2, r2, f2, m2, fs2⟩ := v
  obtain ⟨pcE, top2, -, tls2, df2⟩ := site2
  dsimp only at *
  subst pcE tls2
  simp only [List.forall_mem_cons] at same1
  obtain ⟨a5, -, a13, a14, a15, -⟩ := same1
  -- the text
  obtain ⟨-, t, path, ⟨m3, call3⟩, rdi3, rsi3, rbx3, r12, keep3, same3⟩ := numberMessage (f := f2)
    (fs := fs2) (helpers.work ses work2) room top2 (kept2.1.trans rbx1) rfl
  obtain ⟨work3, trail3⟩ := frame.stored work2 trail2 keep3 (by decide) (by decide)
  have saved3 := saved2.changes keep3 (spots_clear (o := 48#64) (n := 32) (by decide))
    (by simp [throwSaved])
  refine .code path (textString h ses frame call3 (path.direction.trans df2) (by decide) rdi3 rsi3
    work3 fun v buf site4 first4 count4 cap4 work4 trail4 => ?_)
  have saved4 := frame.saved work3 saved3 (trail4.keeps) (lo := 48#64) (n := 32) (by decide)
    (by decide) (by simp [throwSaved])
  replace trail4 := trail3.trans trail4 (List.forall_mem_singleton.mpr
    ⟨_, List.mem_append_left _ (List.mem_singleton_self _), .offsets (by decide)⟩)
  have kept4 := calleeSaved_all.mp site4.kept
  obtain ⟨pc4, r4, f4, m4, fs4⟩ := v
  obtain ⟨pcE, top4, -, tls4, df4⟩ := site4
  dsimp only at *
  subst pcE tls4
  simp only [List.forall_mem_cons] at same3
  obtain ⟨b5, b13, b14, b15, -⟩ := same3
  -- the object's copy
  obtain ⟨-, t, path, ⟨m5, call5⟩, rdi5, rsi5, keep5, same5⟩ := numberDescribe (f := f4)
    (fs := fs4) (helpers.work ses work4) room top4 (kept4.1.trans rbx3) (kept4.2.2.1.trans r12)
  obtain ⟨work5, trail5⟩ := frame.stored work4 trail4 keep5 (by decide) (by decide)
  have saved5 := saved4.changes keep5 (spots_clear (o := 48#64) (n := 32) (by decide))
    (by simp [throwSaved])
  have first5 : readLE t.mem q 8 = buf := by
    have := keep5.read (spots_clear (o := 0#64) (n := 8) (by decide))
    rw [BitVec.add_zero] at this
    exact this.trans first4
  have count5 := (keep5.read (spots_clear (by decide))).trans count4
  have cap5 := (keep5.read (spots_clear (by decide))).trans cap4
  have pair := List.pairwise_cons.mp work5.apart
  refine .code path (describe (n := 22) h.cover ses frame (by decide) (by decide) call5
    (path.direction.trans df4) (by decide) work5 trail5
    (by rw [range .describe rfl]; exact scratch) rdi5 rsi5 (by simp) (by simp) (by simp)
    (pair.1 _ List.mem_cons_self).symm first5 count5 (by decide) ?_ ?_
    fun v rep site6 keep6 error6 work6 trail6 => ?_)
  · simpa using frame.slot 0#64 16 (by decide)
  · have := (SlotsApart.spots (sp := q) (r := (18446744073709547512#64, 4104)) (s := (0#64, 16))
      (by decide))
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using this
  rw [range .describe rfl] at keep6
  have obj : (r2 0, 16) ∈ (rep, 47) :: (buf, 23) :: (r2 0, 16) :: mine := by simp
  have awayO := work6.away _ obj
  have clear6 (o : Word) (n : Nat) (fit : (o + 16392#64).toNat + n ≤ 16472)
      (gap : SlotsApart (18446744073709547512#64, 4096) (o, n)) :
      Clear [(r2 0, 16), (q + 18446744073709547512#64, 4096)] (q + o) n :=
    Clear.apart (r := (q + o, n)) (List.forall_mem_cons.mpr
      ⟨awayO.mono_right (frame.slot o n fit), List.forall_mem_singleton.mpr gap.spots⟩)
  have own5 (o : Word) (n : Nat) (fit : (o + 16392#64).toNat + n ≤ 16472) :
      H.Owned t.mem (q + o) n :=
    work5.owned (r := (q + o, n)) ⟨S, List.mem_cons_self, frame.slot o n fit⟩
  have saved6 := saved5.keeps keep6 (own5 48#64 32 (by decide))
    (clear6 48#64 32 (by decide) (by decide)) (by simp [throwSaved])
  have first6 : readLE v.mem q 8 = buf := by
    have := keep6.read (own5 0#64 8 (by decide)) (clear6 0#64 8 (by decide) (by decide))
    rw [BitVec.add_zero] at this
    exact this.trans first5
  have cap6 := (keep6.read (own5 16#64 8 (by decide)) (clear6 16#64 8 (by decide)
    (by decide))).trans cap5
  have kept6 := calleeSaved_all.mp site6.kept
  simp only [List.forall_mem_cons] at same5
  obtain ⟨c3, -, c12, c13, c14, c15, -⟩ := same5
  -- the class and the throw
  exact numberRaised h helpers ses frame mem site6.pc site6.tls site6.top site6.direction
    (kept6.1.trans (c3.trans (kept4.1.trans rbx3)))
    (kept6.2.2.1.trans (c12.trans (kept4.2.2.1.trans r12)))
    (kept6.2.2.2.1.trans (c13.trans (kept4.2.2.2.1.trans (b13.trans (kept2.2.2.2.1.trans a13)))))
    (kept6.2.2.2.2.1.trans (c14.trans (kept4.2.2.2.2.1.trans (b14.trans
      (kept2.2.2.2.2.1.trans a14)))))
    (kept6.2.2.2.2.2.trans (c15.trans (kept4.2.2.2.2.2.trans (b15.trans
      (kept2.2.2.2.2.2.trans a15)))))
    saved6 first6 cap6 error6 work6 trail6 fun v site raised keep work => next v
      ⟨site.pc, site.top, fun j mem => (site.kept j mem).trans (kept j mem), site.tls,
        site.direction⟩ raised keep work

end BtcLean.Impl.ISA.X86.Interpreter
