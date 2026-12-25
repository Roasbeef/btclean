import BtcLean.Impl.ISA.X86.ThrowDispose
import BtcLean.Impl.ISA.X86.ThrowText
import BtcLean.Impl.ISA.X86.ThrowUnwind

/-!
  # The throw of a complete exception object on x86-64

  The second half of the error path in the constructor of `CScriptNum` sets
  the class of the object, releases the string and calls the runtime.

  Checked claims:
  * `numberRaised`: control goes to the catch block of EvalScript with the
    registers of the constructor's caller.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs q obj rep buf : Word} {mine : List (Word × Nat)} {k o : Nat}
  {g : Nat → Word} {v : State} {post : State → Prop}

/-- The stack that the error may change. -/
def throwSlots : List (Word × Nat) := [(18446744073709535224#64, 16472)]

/-- The two words of the object do not overlap. -/
private theorem fields (a : Word) : Apart (a, 8) (a + 8#64, 8) :=
  (Apart.behind (a := a) (k := 8) (n := 8) 8#64 (by simp) (by simp)).symm

/-- The object is complete except for its class. The constructor throws it. -/
theorem numberRaised (h : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (ses : Session p H lib S base fs) (frame : StackFrame S 16392 80 q) (mem : o ∈ numberCalls)
    (pc : v.pc = coreAMD64ReadNumberBase + 366) (tls : v.fsBase = fs) (top : v.regs 4 = q)
    (df : v.directionFlag = false) (rbx : v.regs 3 = q) (r12 : v.regs 12 = obj)
    (r13 : v.regs 13 = g 13) (r14 : v.regs 14 = g 14) (r15 : v.regs 15 = g 15)
    (saved : Slots v.mem q (throwSaved g (coreAMD64EvalScriptBase + word o)))
    (first : readLE v.mem q 8 = buf) (cap : readLE v.mem (q + 16#64) 8 = 22)
    (error : ErrorText H v.mem obj rep 22)
    (work : HeapWork H S base v.mem ((rep, 47) :: (buf, 23) :: (obj, 16) :: mine) k)
    (trail : HeapTrail H (spots q throwSlots) start v.mem [(rep, 47), (buf, 23), (obj, 16)])
    (next : ∀ v, CallSite (q + 80#64) fs g (coreAMD64EvalScriptBase + 23547) v →
      F.raised v.mem (v.regs 0) → H.Keeps (spots q throwSlots) start v.mem →
      HeapWork H S base v.mem mine k → Served p lib post v) : Served p lib post v := by
  have room : ThrowRoom p q := frame.room ses (by decide)
  have own : (obj, 16) ∈ (rep, 47) :: (buf, 23) :: (obj, 16) :: mine := by simp
  have awayO := work.away _ own
  obtain ⟨pc0, r, f, m, fs0⟩ := v
  dsimp only at *
  subst pc tls
  -- the method table
  obtain ⟨-, x, path, m7, keep7, table7, call7, rdi7, same7⟩ := numberClass (f := f) (fs := fs0)
    (helpers.work ses work) room top rbx r12
    (ses.writable work (r := (obj, 8)) ⟨_, List.mem_cons_of_mem _ own, .head (by decide)⟩
      (show 8 < 2 ^ 47 by decide))
  have link7 : Changes (spots q [(18446744073709551608#64, 8)]) m7 x.mem := by
    rw [call7.mem, linkSlot_eq]
    exact storeLE_changes
  have head : Part (obj, 8) (obj, 16) := .head (by decide)
  have tail : Part (obj + 8#64, 8) (obj, 16) :=
    .at_ (s := (obj, 16)) 8#64 8 (show (8#64 : Word).toNat + 8 ≤ 16 by decide)
  have split : Apart (obj, 8) (obj + 8#64, 8) := fields obj
  have own7 := work.owned (r := (obj, 8)) ⟨_, List.mem_cons_of_mem _ own, head⟩
  have pair6 := List.pairwise_cons.mp work.apart
  have pair6' := List.pairwise_cons.mp pair6.2
  have textO : Apart (rep, 47) (obj, 16) := pair6.1 _ (by simp)
  have textB : Apart (rep, 47) (buf, 23) := pair6.1 _ (by simp)
  have bufO : Apart (buf, 23) (obj, 16) := pair6'.1 _ (by simp)
  have textS := work.away _ List.mem_cons_self
  have work7' := work.changes keep7 (List.forall_mem_singleton.mpr
    ⟨_, List.mem_cons_of_mem _ own, head⟩)
  have trail7' := trail.changes keep7 (List.forall_mem_singleton.mpr own7)
    (List.forall_mem_singleton.mpr ⟨(obj, 16), by simp, head⟩)
  have error7' := error.keeps (.changes keep7 (List.forall_mem_singleton.mpr own7))
    (work7'.live _ List.mem_cons_self) (work.owned (r := (obj + 8#64, 8))
      ⟨_, List.mem_cons_of_mem _ own, tail⟩) (List.forall_mem_singleton.mpr split)
    (List.forall_mem_singleton.mpr (textO.symm.mono head))
  obtain ⟨work7, trail7⟩ := frame.stored work7' trail7' link7 (by decide) (by decide)
  have stackO {os : List (Word × Nat)}
      (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 16392).toNat + o.2 ≤ 16392 + 80) :
      ∀ r ∈ spots q os, Apart r (obj, 16) ∧ Apart r (rep, 47) := fun r mem =>
    ⟨(awayO.mono_right (frame.slots fit r mem)).symm,
      (textS.mono_right (frame.slots fit r mem)).symm⟩
  have low7 := stackO (os := [(18446744073709551608#64, 8)]) (by decide)
  have error7 := error7'.keeps (.changes link7 (frame.owned work7' (by decide)))
    (work7.live _ List.mem_cons_self) (work7'.owned (r := (obj + 8#64, 8))
      ⟨_, List.mem_cons_of_mem _ own, tail⟩) (fun r mem => (low7 r mem).1.mono_right tail)
    (fun r mem => (low7 r mem).2)
  replace table7 := (link7.read (Clear.apart (r := (obj, 8)) fun r mem =>
    (low7 r mem).1.mono_right head)).trans table7
  have clear7 (o : Word) (n : Nat) (fit : (o + 16392#64).toNat + n ≤ 16472) :
      Clear [(obj, 8)] (q + o) n := Clear.apart (r := (q + o, n))
    (List.forall_mem_singleton.mpr ((awayO.mono head).mono_right (frame.slot o n fit)))
  have saved7 := (saved.changes keep7 (clear7 48#64 32 (by decide)) (by simp [throwSaved])).changes
    link7 (spots_clear (o := 48#64) (n := 32) (by decide)) (by simp [throwSaved])
  have first7 : readLE x.mem q 8 = buf := by
    have := (link7.read (spots_clear (o := 0#64) (n := 8) (by decide))).trans
      (keep7.read (clear7 0#64 8 (by decide)))
    rw [BitVec.add_zero] at this
    exact this.trans first
  have cap7 := ((link7.read (spots_clear (o := 16#64) (n := 8) (by decide))).trans
    (keep7.read (clear7 16#64 8 (by decide)))).trans cap
  -- the string is released
  refine .code path (disposeText h.linked ses frame call7 (path.direction.trans df) (by decide) rdi7
    first7 cap7 (work7.perm (.swap _ _ _)) trail7 (by simp)
    fun v site8 keep8 work8 trail8 => ?_)
  have gap8 : ∀ r ∈ (buf, 23) :: spots q belowSlots, Apart r (obj, 16) ∧ Apart r (rep, 47) :=
    List.forall_mem_cons.mpr ⟨⟨bufO, textB.symm⟩, stackO (by decide)⟩
  have clear8 {r : Word × Nat} (gap : ∀ z ∈ (buf, 23) :: spots q belowSlots, Apart z r) :
      Clear ((buf, 23) :: spots q belowSlots) r.1 r.2 := Clear.apart gap
  have error8 := error7.keeps keep8 (work8.live _ List.mem_cons_self) (work7.owned
    (r := (obj + 8#64, 8)) ⟨_, List.mem_cons_of_mem _ own, tail⟩)
    (fun r mem => (gap8 r mem).1.mono_right tail) (fun r mem => (gap8 r mem).2)
  have table8 := (keep8.read (work7.owned (r := (obj, 8)) ⟨_, List.mem_cons_of_mem _ own, head⟩)
    (clear8 fun r mem => (gap8 r mem).1.mono_right head)).trans table7
  have bufS := work.away (buf, 23) (by simp)
  have saved8 := saved7.keeps keep8 (work7.owned (r := (q + 48#64, 32))
      ⟨S, List.mem_cons_self, frame.slot _ _ (by decide)⟩)
    (clear8 (r := (q + 48#64, 32)) (List.forall_mem_cons.mpr
      ⟨bufS.mono_right (frame.slot _ _ (by decide)), spots_apart (zs := [(48#64, 32)])
        (by decide) |> fun gap r mem => gap r mem _ (by simp [spots])⟩)) (by simp [throwSaved])
  have kept8 := calleeSaved_all.mp site8.kept
  obtain ⟨pc8, r8, f8, m8, fs8⟩ := v
  obtain ⟨pcE, top8, -, tls8, df8⟩ := site8
  dsimp only at *
  subst pcE tls8
  simp only [List.forall_mem_cons] at same7
  obtain ⟨-, -, a12, a13, a14, a15, -⟩ := same7
  -- the call of the runtime
  obtain ⟨-, x, path, ⟨m9, call9⟩, rdi9, rsi9, rdx9, keep9, same9⟩ := numberRaise (f := f8)
    (fs := fs8) (helpers.work ses work8) room top8 (kept8.2.2.1.trans (a12.trans r12))
  simp only [List.forall_mem_cons] at same9
  obtain ⟨-, -, -, b13, b14, b15, -⟩ := same9
  obtain ⟨work9, trail9⟩ := frame.stored work8 trail8 keep9 (by decide) (by decide)
  have error9 := error8.keeps (.changes keep9 (frame.owned work8 (by decide)))
    (work9.live _ List.mem_cons_self) (work8.owned (r := (obj + 8#64, 8))
      ⟨(obj, 16), by simp, tail⟩) (fun r mem => (low7 r mem).1.mono_right tail)
    (fun r mem => (low7 r mem).2)
  have table9 := (keep9.read (Clear.apart (r := (obj, 8)) fun r mem =>
    (low7 r mem).1.mono_right head)).trans table8
  have saved9 := saved8.changes keep9 (spots_clear (o := 48#64) (n := 32) (by decide))
    (by simp [throwSaved])
  have link9 := call9.link
  rw [call9.top, linkSlot_eq] at link9
  have top9 := call9.top
  rw [linkSlot_eq] at top9
  obtain ⟨there, caught, rsp, regs⟩ := caught_number mem top9 link9 saved9
    (b13.trans (kept8.2.2.2.1.trans (a13.trans r13)))
    (b14.trans (kept8.2.2.2.2.1.trans (a14.trans r14)))
    (b15.trans (kept8.2.2.2.2.2.trans (a15.trans r15)))
  refine .code path (raise (n := 22) h.cover ses frame (by decide) (by decide) call9
    (path.direction.trans df8) (by decide) work9 trail9 ⟨_, List.mem_singleton_self _, ?_⟩
    (by simp) ⟨error9, work9.live (obj, 16) (by simp), textO.symm, table9, by decide⟩ rdi9 rsi9 rdx9
    (h.loaded work9) caught ?_ fun v raised work10 trail10 => ?_)
  · rw [throwRange, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact .offsets (by decide)
  · rw [rsp, top9]
    have size : (q + 80#64 - (q + 18446744073709551608#64)).toNat = 88 := by bv_omega
    rw [size]
    exact room.load _ _ (by decide)
  · have six := calleeSaved_all.mp regs
    refine next v ⟨raised.pc, (raised.kept 4 (by simp)).trans rsp, ?_, raised.tls.trans call9.tls,
      raised.direction⟩ raised.raised trail10.keeps work10
    rw [calleeSaved_all]
    exact ⟨(raised.kept 3 (by simp)).trans six.1, (raised.kept 5 (by simp)).trans six.2.1,
      (raised.kept 12 (by simp)).trans six.2.2.1, (raised.kept 13 (by simp)).trans six.2.2.2.1,
      (raised.kept 14 (by simp)).trans six.2.2.2.2.1,
      (raised.kept 15 (by simp)).trans six.2.2.2.2.2⟩

end BtcLean.Impl.ISA.X86.Interpreter
