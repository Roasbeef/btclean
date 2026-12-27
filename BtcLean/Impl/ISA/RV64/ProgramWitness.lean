import BtcLean.Impl.ISA.RV64.ProgramTurn

/-!
  # Step goes from the witness program to the key hash script on RV64

  This joins the check of the locking script, the call to
  verifyWitnessProgram and the load of the new script. It is all of Step's
  work between the two scripts of a P2WPKH spend.

  Checked claims:
  * If the program is true and the witness has two items of at most 520 bytes,
    then every run reaches the tokenizer setup with the key hash script of the
    program.
  * The stack then holds the two witness items.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {a : StackArea} {g vm main wit cap pair prog room rows input buf icap count : Word}
  {e n x y : Nat} {m : Memory} {r : Nat → Word} {digest : List UInt8}

/-- A P2WPKH spend whose program is true gets to the key hash script. -/
theorem turnProgram (tools : VerifyTools p lib H I m e) (f : GoFrame p H a g I m m)
    (cached : writerAssert.Cached p H m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 712 ≤ a.depth ∧ e + 528 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition))
    (pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool))
    (top : r 2 = a.sp) (thread : r 27 = g) (saved : readLE m (a.sp + word 264) 8 = vm)
    (index : readLE m (vm + word 152) 8 = 1)
    (unmarked : readLE m (vm + word 82) 1 = 0) (plain : readLE m (vm + word 80) 2 = 0)
    (untapped : readLE m (vm + word 424) 8 = 0)
    (scripts : readLE m (vm + word 128) 8 = pair ∧ readLE m (vm + word 136) 8 = 2 ∧
      readLE m (vm + word 144) 8 = 2) (array : Span I pair 48 ∧ Span p.readable pair 48)
    (stack : readLE m (vm + word 288) 8 = main ∧ readLE m (vm + word 296) 8 = 2 ∧
      readLE m (vm + word 304) 8 = 1003)
    (last : NewEngine.SliceAt m (StackPush.slot main 1) buf (word digest.length) icap)
    (result : Span I buf digest.length ∧ Span p.readable buf digest.length)
    (view : Stored buf digest m) (yes : Script.castToBool digest = true)
    (program : readLE m (vm + word 392) 8 = prog ∧ readLE m (vm + word 400) 8 = 20 ∧
      readLE m (vm + word 408) 8 = room) (some_ : prog ≠ 0)
    (version : readLE m (vm + word 384) 8 = 0) (length : digest.length = 20)
    (source : Span I prog 20 ∧ Span p.readable prog 20) (bytes : Stored prog digest m)
    (inputs : readLE m (vm + word 16) 8 = rows ∧ readLE m (vm + word 24) 8 = count)
    (chosen : readLE m (vm + word 72) 8 = word n) (bound : (word n).toNat < count.toNat)
    (row : DataAccess p.readable (rows + word (8 * n)) 8 ∧ Span I (rows + word (8 * n)) 8)
    (at_ : readLE m (rows + word (8 * n)) 8 = input)
    (fields : Span p.readable input 88 ∧ Span I input 88) (inputAligned : input.toNat % 8 = 0)
    (header : readLE m (input + word 64) 8 = wit ∧ readLE m (input + word 72) 8 = 2 ∧
      readLE m (input + word 80) 8 = cap)
    (witness : Span I wit (24 * 2) ∧ Span p.readable wit (24 * 2) ∧ wit.toNat % 8 = 0)
    (sizes : readLE m (wit + word 8) 8 = word x ∧ readLE m (wit + word 32) 8 = word y)
    (small : x ≤ 520 ∧ y ≤ 520) (left : verifyCost H ≤ H.room m)
    (next : ∀ t o arr, Turned p H a g I vm main wit pair o arr digest m t →
      Served p lib post t) :
    Served p lib post ⟨btcdRV64EngineStepBase + 292, r, m⟩ := by
  refine .block (checkedRun f cached own align items mainAligned apart (by omega) slots step check
    pop tools.nip top thread saved index unmarked untapped scripts.2.1 stack last result view yes
    (by omega) (program.1.trans_ne some_)) fun s1 done => ?_
  obtain ⟨pc, r1, m1⟩ := s1
  obtain ⟨at1, sp1, g1, nil, f1, grown, cached1, index1, count1, field, slot⟩ := done
  dsimp only at at1 sp1 g1 nil f1 grown cached1 index1 count1 field slot
  subst pc
  have get (off k : Nat) {v : Word} (old : readLE m (vm + word off) k = v)
      (fits : off + k ≤ 440 ∧ (off + k ≤ 152 ∨ 168 ≤ off) ∧ (off + k ≤ 296 ∨ 304 ≤ off) ∧
        (off + k ≤ 376 ∨ 384 ≤ off)) : readLE m1 (vm + word off) k = v :=
    (field off k fits.1 fits.2.1 fits.2.2.1 fits.2.2.2).trans old
  have same {b : Word} {k : Nat} (span : Span I b k) : readLE m1 b k = readLE m b k := f1.read span
  have step1 : Linked p I m1 (btcdRV64EngineStepBase, btcdRV64EngineStep) :=
    ⟨step.1, step.2.1, step.now f1⟩
  have own1 := own.after grown
  have items1 := items.after grown
  have plain1 := get 80 2 plain (by decide)
  have saved1 := (slot 264 (by omega)).trans saved
  refine (programRun (x := x) (y := y) (tools.carry (fun _ h => h) f1.same) f1.rebase cached1 own1
    align items1 mainAligned apart deep slots step1 sp1 g1 nil saved1 plain1
    ⟨get 128 8 scripts.1 (by decide), get 136 8 scripts.2.1 (by decide), get 144 8 scripts.2.2
      (by decide)⟩ array
    ⟨get 288 8 stack.1 (by decide), count1, get 304 8 stack.2.2 (by decide)⟩
    ⟨get 392 8 program.1 (by decide), get 400 8 program.2.1 (by decide), get 408 8 program.2.2
      (by decide)⟩ some_
    (get 384 8 version (by decide)) length source
    (fun i hi => (f1.same _ (source.1.2 i (by omega))).trans (bytes i hi))
    ⟨get 16 8 inputs.1 (by decide), get 24 8 inputs.2 (by decide)⟩ (get 72 8 chosen (by decide))
      bound row.1
    ((same row.2).trans at_) fields.1 inputAligned
    ⟨(same (fields.2.field 64 8 (by decide))).trans header.1,
      (same (fields.2.field 72 8 (by decide))).trans header.2.1,
      (same (fields.2.field 80 8 (by decide))).trans header.2.2⟩ witness
    ⟨(same (witness.1.field 8 8 (by decide))).trans sizes.1,
      (same (witness.1.field 32 8 (by decide))).trans sizes.2⟩ small
    (left.trans (by simpa using grown.room))).bind fun t ⟨o, arr, done⟩ => ?_
  refine Served.block (loadRun done f1.rebase own1 align apart slots length step1 saved1 plain1
      index1)
    fun u last => next u o arr ?_
  exact { last with
    frame := ⟨last.frame.held, last.frame.aligned, last.frame.used, last.frame.guard, f.bound,
      f.mark, last.frame.off, fun x mem => (last.frame.same x mem).trans (f1.same x mem),
      last.frame.safe⟩
    grown := by simpa using grown.trans last.grown
    old := fun i hi => (last.old i hi).trans (f1.same _ (array.1.2 i hi))
    placed := fun j lt x mem => (last.placed j lt x mem).trans (by
      obtain ⟨fits, -, eq⟩ := SavedStack.small_x mem
      rw [eq, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact same (witness.1.field _ 8 (by omega)))
    field := fun off k fits x1 x2 x3 => (last.field off k fits x1 x2 x3).trans
      (field off k fits (by omega) x2 x3)
    slot := fun off low fits => (last.slot off low fits).trans (slot off fits) }

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
