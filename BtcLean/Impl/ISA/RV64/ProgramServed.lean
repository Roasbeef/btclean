import BtcLean.Impl.ISA.RV64.ProgramCall
import BtcLean.Impl.ISA.RV64.ProgramRun

/-!
  # Step calls verifyWitnessProgram for a key hash on RV64

  Step reads the witness of the checked input and passes it to
  verifyWitnessProgram.

  Checked claims:
  * Every run returns from the call with the key hash script in the script list
    and the two witness items on the stack.
  * The words of Step's frame above the argument space are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {a : StackArea} {g vm main wit cap pair prog room rows input count : Word} {e n x y : Nat}
  {m : Memory} {r : Nat → Word} {digest : List UInt8}

/-- The words of a frame above the argument space. -/
abbrev upper (a : StackArea) : Word → Prop := Inner (a.sp + word 40) (a.top - 40)

/-- The frame of Step for the call. Its upper words are inputs. -/
theorem upperFrame (f : GoFrame p H a g I m m) (slots : 296 ≤ a.top) :
    GoFrame p H ⟨a.sp, a.depth, 40⟩ g (fun x => I x ∨ upper a x) m m := by
  have words : ∀ x, upper a x → ∃ i, i < a.top - 40 ∧ x = a.sp + word (40 + i) :=
      fun x mem => ⟨_, mem, by
    rw [word, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc,
      BitVec.add_comm (a.sp + _), show a.sp + BitVec.ofNat 64 40 = a.sp + word 40 from rfl,
      BitVec.sub_add_cancel]⟩
  refine (f.enter (d := a.depth) (top := 40) le_rfl (by omega)).protect (fun x mem => ?_)
    fun x mem => ?_
  · obtain ⟨i, hi, rfl⟩ := words x mem
    have low := f.held.deep
    have wide := (f.held.base f.held.read).1
    have base : (a.sp - word a.depth).toNat = a.sp.toNat - a.depth := StackArea.below_nat (by omega)
    unfold StackArea.Off
    dsimp only
    rw [BitVec.toNat_sub, base, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨i, hi, rfl⟩ := words x mem
  exact f.used.area.2 (40 + i) (by omega)

/-- An object outside Step's area, seen by the call. -/
theorem upperOwned {o : Word} {n : Nat} (own : GoOwned p H a I o n m) (f : GoFrame p H a g I m m)
    (slots : 296 ≤ a.top) :
    GoOwned p H ⟨a.sp, a.depth, 40⟩ (fun x => I x ∨ upper a x) o n m :=
  (own.enter f (d := a.depth) (top := 40) le_rfl (by omega)).beside
    (own.frame f (off := 40) (l := a.top - 40) (by omega)).flip

/-- An object that misses the call's area and the upper words misses Step's
area. -/
theorem upperOff {o : Word} {n : Nat} (f : GoFrame p H a g I m m) (slots : 296 ≤ a.top)
    {heap : Memory} (own : GoOwned p H ⟨a.sp, a.depth, 40⟩ (fun x => I x ∨ upper a x) o n heap) :
    Span a.Off o n := by
  refine ⟨own.off.1, fun i hi => ?_⟩
  have lower := own.off.2 i hi
  have low := f.held.deep
  have wide := (f.held.base f.held.read).1
  have base : (a.sp - word a.depth).toNat = a.sp.toNat - a.depth := StackArea.below_nat (by omega)
  by_contra inside
  unfold StackArea.Off at lower inside
  dsimp only at lower
  have at_ : upper a (o + word i) := by
    change (o + word i - (a.sp + word 40)).toNat < a.top - 40
    have place := (o + word i).isLt
    change ¬ a.depth + a.top ≤ (o + word i - (a.sp - word a.depth)).toNat at inside
    change a.depth + 40 ≤ (o + word i - (a.sp - word a.depth)).toNat at lower
    generalize o + word i = z at *
    rw [BitVec.toNat_sub, base] at lower inside
    rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have far := own.apart _ (.inr at_)
  have same : (o + word i - o).toNat = i := by
    have := own.off.1
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  omega

/-- Every run calls verifyWitnessProgram and gets the script and the
witness. -/
theorem programRun (tools : VerifyTools p lib H I m e) (f : GoFrame p H a g I m m)
    (cached : writerAssert.Cached p H m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 712 ≤ a.depth ∧ e + 528 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (top : r 2 = a.sp) (thread : r 27 = g) (nil : r 10 = 0)
    (saved : readLE m (a.sp + word 264) 8 = vm) (plain : readLE m (vm + word 80) 2 = 0)
    (scripts : readLE m (vm + word 128) 8 = pair ∧ readLE m (vm + word 136) 8 = 2 ∧
      readLE m (vm + word 144) 8 = 2) (array : Span I pair 48 ∧ Span p.readable pair 48)
    (stack : readLE m (vm + word 288) 8 = main ∧ readLE m (vm + word 296) 8 = word 1 ∧
      readLE m (vm + word 304) 8 = 1003)
    (program : readLE m (vm + word 392) 8 = prog ∧ readLE m (vm + word 400) 8 = 20 ∧
      readLE m (vm + word 408) 8 = room) (some_ : prog ≠ 0)
    (version : readLE m (vm + word 384) 8 = 0) (length : digest.length = 20)
    (source : Span I prog 20 ∧ Span p.readable prog 20) (bytes : Stored prog digest m)
    (inputs : readLE m (vm + word 16) 8 = rows ∧ readLE m (vm + word 24) 8 = count)
    (chosen : readLE m (vm + word 72) 8 = word n) (bound : (word n).toNat < count.toNat)
    (row : DataAccess p.readable (rows + word (8 * n)) 8)
    (at_ : readLE m (rows + word (8 * n)) 8 = input)
    (fields : Span p.readable input 88) (inputAligned : input.toNat % 8 = 0)
    (header : readLE m (input + word 64) 8 = wit ∧ readLE m (input + word 72) 8 = 2 ∧
      readLE m (input + word 80) 8 = cap)
    (witness : Span I wit (24 * 2) ∧ Span p.readable wit (24 * 2) ∧ wit.toNat % 8 = 0)
    (sizes : readLE m (wit + word 8) 8 = word x ∧ readLE m (wit + word 32) 8 = word y)
    (small : x ≤ 520 ∧ y ≤ 520) (left : verifyCost H ≤ H.room m) :
    Served p lib (fun t => ∃ o arr, Installed p H ⟨a.sp, a.depth, 40⟩ g (fun x => I x ∨ upper a x)
      vm main wit pair o arr (btcdRV64EngineStepBase + 768) digest m t)
      ⟨btcdRV64EngineStepBase + 722, r, m⟩ := by
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  refine .block (witnessCall step.2.2 step.1 read f.aligned own.read align top nil saved inputs
    chosen bound row at_ fields inputAligned (wit := wit) (len := 2) (cap := cap) ?_) ?_
  · simp only [NewEngine.SliceAt, BitVec.add_assoc]
    refine ⟨?_, header.2.1, header.2.2⟩
    exact header.1
  rintro ⟨pc, r3, m3⟩ ⟨at3, link3, sp3, g3, args⟩
  obtain ⟨b10, b11, b12, b13, mem3⟩ := args
  dsimp only at at3 link3 sp3 g3 b10 b11 b12 b13 mem3
  subst pc mem3
  have more : ∀ x, I x → I x ∨ upper a x := fun _ => .inl
  have stack2 : NewEngine.SliceAt m3 (vm + 288) main (word 1) 1003 := by
    simp only [NewEngine.SliceAt, BitVec.add_assoc]
    refine ⟨?_, stack.2.1, stack.2.2⟩
    exact stack.1
  have p1 : readLE m3 (vm + 392) 8 = prog ∧ readLE m3 (vm + 400) 8 = 20 ∧
      readLE m3 (vm + 408) 8 = room := program
  have p2 : readLE m3 (vm + 384) 8 = 0 := version
  have p3 : readLE m3 (vm + 80) 2 = 0 := plain
  have p4 : readLE m3 (vm + 128) 8 = pair ∧ readLE m3 (vm + 136) 8 = 2 ∧
      readLE m3 (vm + 144) 8 = 2 := scripts
  have run := verifyRun (S := a.sp) (D := a.depth) (I := fun x => I x ∨ upper a x) (g := g)
    (s := ⟨btcdRV64VerifyWitnessProgramBase, r3, m3⟩) (link := btcdRV64EngineStepBase + 768)
    (vm := vm) (main := main) (wit := wit) (pair := pair) (digest := digest) (k := 1)
    (prog := prog) (room := room) (cap := cap) (x := x) (y := y) (e := e)
    (tools.carry more fun _ _ => rfl) rfl (upperFrame f slots) cached (upperOwned own f slots) align
    (upperOwned items f slots) mainAligned apart deep sp3 (g3.trans thread) link3 (by decide)
    ⟨b10, b11, b12, b13⟩ p1 some_ p2 p3 length ⟨source.1.mono more, source.2⟩ bytes
    p4 ⟨array.1.mono more, array.2⟩ stack2 (by decide) (by decide)
    ⟨witness.1.mono more, witness.2⟩ sizes small left
  exact run

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
