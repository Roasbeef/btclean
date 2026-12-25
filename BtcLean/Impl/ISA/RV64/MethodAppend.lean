import BtcLean.Impl.ISA.RV64.MethodOutcome

/-!
  # The code of a push inside a stack method on RV64

  The Go compiler puts the code of a push into every method that pushes. The
  tactic here follows that code.

  Checked claims:
  * The array has a free slot, so the push does not ask for a larger array.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main : Word} {depth slots cost : Nat} {I : Word → Prop} {start first m : Memory}
  {l : Fields} {xs : List Item}

/-- The array has a free slot, so a push does not ask for a larger array. -/
theorem fits_array {n slots : Nat} (free : n < slots) (small : slots < 2 ^ 31) :
    decide ((word (n + 1)).toNat ≤ (word slots).toNat) = true := by
  rw [decide_eq_true_iff, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The routine can load the header of the stack object. -/
theorem StackStage.loads
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m) :
    DataAccess p.readable (stk + 8) 8 ∧ DataAccess p.readable stk 8 ∧
      DataAccess p.readable (stk + 16) 8 :=
  ⟨⟨lined_add b.owned.lined.1 (by decide), b.owned.count.read⟩,
    ⟨b.owned.lined.1, b.owned.fixed.1.1⟩,
    ⟨lined_add b.owned.lined.1 (by decide), b.owned.fixed.2.1⟩⟩

/-- The byte offset behind `n` records. -/
theorem times_24 (n : Nat) : 24 * word n = word (24 * n) := by
  rw [word, word, BitVec.ofNat_mul]
  rfl

/-- `rv_append code quiet text run b free main here F x ptr size room` follows
the code of a push of the item `x`, from the comparison of the capacity to the
last store. The array starts at `main`. The flag of the write barrier lies `F`
bytes after the start `here` of the code. The last three arguments show that the
registers hold the item. Afterwards `b` describes the longer stack. -/
macro (name := rvAppend) "rv_append " code:ident quiet:term:max text:ident run:ident
    b:ident free:ident main:ident here:ident F:num x:term:max ptr:term:max size:term:max
    room:term:max : tactic =>
  `(tactic| (
    rw [ite_eq_left (fits_array $free (StackStage.owned $b).small)]
    rv_step $text:ident $run:ident []
    refine StackStage.pushCount $b $code $x rfl rfl fun _ w $text => ?_
    rv_step $text:ident $run:ident [times_24, Nip.below_slot $main]
    refine StackStage.pushSize $b w $free $code rfl $size fun _ w $text => ?_
    rv_step $text:ident $run:ident [times_24, Nip.below_slot $main]
    refine StackStage.pushRoom $b w $free $code rfl $room fun _ w $text => ?_
    have flag : $here + BitVec.ofNat 64 $F:num = TokenizerImages.btcdRV64Barrier := by decide
    rv_step $text:ident $run:ident []
    simp only [BitVec.reduceNeg, BitVec.reduceAdd, flag, Quiet.now $quiet w.stage.kept.frame]
    rw [ite_eq_left (by decide)]
    refine ⟨⟨by decide, ($quiet).1.mono fun _ r => r.1⟩, ?_⟩
    rv_step $text:ident $run:ident [times_24, Nip.below_slot $main]
    refine StackStage.pushAddress $b w $free $code rfl $ptr fun _ $b _ $text => ?_
    clear w flag))

end BtcLean.Impl.ISA.RV64.Method
