import BtcLean.Impl.ISA.RV64.ConditionServed
import BtcLean.Impl.ISA.RV64.ProgramCall
import BtcLean.Impl.ISA.RV64.ProgramRun

/-!
  # Step accepts the locking script of a P2WPKH output on RV64

  At the end of the locking script, Step pops its result, which is the
  program itself.

  Checked claims:
  * If the program is true, then every run gets to the test of the returned
    error with a nil error, and the stack has one item left.
  * The script index is then two, and the inputs are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.ScriptHash (checking conditionRun)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {a : StackArea} {g vm main buf icap : Word} {m : Memory} {r : Nat → Word} {digest : List UInt8}

/-- The state after the check of the locking script. -/
structure Checked (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm : Word) (m : Memory) (t : State) : Prop where
  /-- Step tests the returned error. -/
  pc : t.pc = btcdRV64EngineStepBase + 722
  /-- The stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The error is nil. -/
  nil : t.regs 10 = 0
  /-- The frame of Step, with its inputs unchanged. -/
  frame : GoFrame p H a g I m t.mem
  /-- No heap was spent. -/
  grown : H.Grown 0 m t.mem
  /-- The caches of the assertion are valid. -/
  cached : writerAssert.Cached p H t.mem
  /-- The script index is two, and the counters are reset. -/
  index : readLE t.mem (vm + word 152) 8 = 2 ∧ readLE t.mem (vm + word 160) 8 = 0 ∧
    readLE t.mem (vm + word 376) 8 = 0
  /-- The stack has one item. -/
  count : readLE t.mem (vm + word 296) 8 = word 1
  /-- The other fields of the engine are unchanged. -/
  field : ∀ off k, off + k ≤ 440 → off + k ≤ 152 ∨ 168 ≤ off → off + k ≤ 296 ∨ 304 ≤ off →
    off + k ≤ 376 ∨ 384 ≤ off →
    readLE t.mem (vm + word off) k = readLE m (vm + word off) k
  /-- The frame of Step is unchanged. -/
  slot : ∀ off, off + 8 ≤ a.top →
    readLE t.mem (a.sp + word off) 8 = readLE m (a.sp + word off) 8

/-- Two effects on the engine leave a field alone. -/
private theorem slot_split {off k : Nat} {m1 : Memory}
    (own : Span p.readable vm 440) (fits : off + k ≤ 440) (x1 : off + k ≤ 152 ∨ 168 ≤ off)
    (x3 : off + k ≤ 376 ∨ 384 ≤ off) (mem1 : m1 = checking m vm) :
    readLE m1 (vm + word off) k = readLE m (vm + word off) k := by
  have away (c : Nat) (hc : c + 8 ≤ off ∨ off + k ≤ c) (lt : c + 8 ≤ 440) :
      DisjointRead (vm + BitVec.ofNat 64 c) 8 (vm + word off) k := by
    intro i hi
    have := own.1
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [mem1]
  exact ((away 152 (by omega) (by decide)).read_store _ _).trans
    (((away 160 (by omega) (by decide)).read_store _ _).trans
      ((away 376 (by omega) (by decide)).read_store _ _))

/-- Every run accepts a true program. -/
theorem checkedRun (f : GoFrame p H a g I m m) (cached : writerAssert.Cached p H m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (deep : 208 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition))
    (pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (top : r 2 = a.sp) (thread : r 27 = g) (saved : readLE m (a.sp + word 264) 8 = vm)
    (index : readLE m (vm + word 152) 8 = 1) (unmarked : readLE m (vm + word 82) 1 = 0)
    (untapped : readLE m (vm + word 424) 8 = 0) (length : readLE m (vm + word 136) 8 = 2)
    (stack : readLE m (vm + word 288) 8 = main ∧ readLE m (vm + word 296) 8 = 2 ∧
      readLE m (vm + word 304) 8 = 1003)
    (last : NewEngine.SliceAt m (StackPush.slot main 1) buf (word digest.length) icap)
    (result : Span I buf digest.length ∧ Span p.readable buf digest.length)
    (view : Stored buf digest m) (yes : Script.castToBool digest = true)
    (limit : digest.length < 2 ^ 63)
    (program : readLE m (vm + word 392) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩ (Checked p H a g I vm m) := by
  have aligned := f.aligned
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have code {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  refine follow (checkCall step.2.2 step.1 (code step.2.1) read aligned own.read own.write align
    top saved index unmarked program) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, link1, sp1, g1, a10, a11, mem1⟩
  dsimp only at at1 link1 sp1 g1 a10 a11 mem1
  subst pc
  have writes1 : Framed m m1 vm 440 := by
    rw [mem1]
    exact Framed.write (by decide) (Framed.write (by decide) (Framed.write (by decide)
      fun _ _ _ => rfl))
  obtain ⟨f1, own1⟩ := f.wrote own writes1
  have grown1 : H.Grown 0 m m1 :=
    .plain fun x mine => Changes.framed writes1 (List.mem_singleton_self _) x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact own.records mine
  have rowGap : DisjointRead vm 440 (StackPush.slot main 1) 24 :=
    apart.flip.field (24 * 1) 24 (by omega)
  have field1 (off k : Nat) (fits : off + k ≤ 440) (x1 : off + k ≤ 152 ∨ 168 ≤ off)
      (x3 : off + k ≤ 376 ∨ 384 ≤ off) :
      readLE m1 (vm + word off) k = readLE m (vm + word off) k :=
    slot_split own.read fits x1 x3 mem1
  have reset : readLE m1 (vm + 152) 8 = 2 ∧ readLE m1 (vm + 160) 8 = 0 ∧
      readLE m1 (vm + 376) 8 = 0 := by
    rw [mem1]
    simp (disch := decide) only [checking, Execute.resetCounters, DisjointRead.read_field,
      Scan.read_eight, and_self]
  have stack1 : NewEngine.SliceAt m1 (vm + 288) main (word (1 + 1)) 1003 := by
    simp only [NewEngine.SliceAt, BitVec.add_assoc]
    refine ⟨?_, (field1 296 8 (by decide) (by decide) (by decide)).trans stack.2.1,
      (field1 304 8 (by decide) (by decide) (by decide)).trans stack.2.2⟩
    exact (field1 288 8 (by decide) (by decide) (by decide)).trans stack.1
  have now1 {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Linked p I m1 t :=
    ⟨l.1, l.2.1, l.now f1⟩
  -- The result of the locking script.
  refine follow (conditionRun f1.rebase own1 align (items.after grown1) mainAligned (by omega)
    (now1 check) (now1 pop) (now1 nip) link1 (by decide) sp1 (g1.trans thread) ⟨a10, a11⟩
    ⟨reset.1, (field1 136 8 (by decide) (by decide) (by decide)).trans length⟩
    ((field1 424 8 (by decide) (by decide) (by decide)).trans untapped) (by decide) stack1
    ⟨(writes1 _ _ (rowGap.field 0 8 (by decide))).trans last.1,
      (writes1 _ _ (rowGap.field 8 8 (by decide))).trans last.2.1,
      (writes1 _ _ (rowGap.field 16 8 (by decide))).trans last.2.2⟩ result
    (fun j hj => (f1.same _ (result.1.2 j hj)).trans (view j hj)) yes limit) ?_
  rintro ⟨pc, r2, m2⟩ ⟨at2, sp2, g2, nil2, f2, grown2, outer2, count2, field2, slot2⟩
  dsimp only at at2 sp2 g2 nil2 f2 grown2 outer2 count2 field2 slot2
  subst pc
  have same2 : ∀ x, I x → m2 x = m x := fun x mem => (f2.same x mem).trans (f1.same x mem)
  have before : H.Grown 0 m m2 := grown1.trans grown2
  have fields2 (off k : Nat) (fits : off + k ≤ 440) (x1 : off + k ≤ 152 ∨ 168 ≤ off)
      (x2 : off + k ≤ 296 ∨ 304 ≤ off) (x3 : off + k ≤ 376 ∨ 384 ≤ off) :
      readLE m2 (vm + word off) k = readLE m (vm + word off) k :=
    (field2 off k fits x2).trans (field1 off k fits x1 x3)
  have slots2 (off : Nat) (fits : off + 8 ≤ a.top) :
      readLE m2 (a.sp + word off) 8 = readLE m (a.sp + word off) 8 :=
    (slot2 off fits).trans (writes1 _ _ (own.frame f fits).flip)
  have cached2 : writerAssert.Cached p H m2 := cached.same fun x mine =>
    (outer2 x (f.held.records x mine) (own.records mine)).trans
      (Changes.framed writes1 (List.mem_singleton_self _) x fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact own.records mine)
  refine ⟨_, .refl, rfl, sp2, g2, nil2, f.grow before same2, before, cached2, ⟨?_, ?_, ?_⟩, count2,
    fields2, slots2⟩
  · exact (field2 152 8 (by decide) (by decide)).trans reset.1
  · exact (field2 160 8 (by decide) (by decide)).trans reset.2.1
  · exact (field2 376 8 (by decide) (by decide)).trans reset.2.2

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
