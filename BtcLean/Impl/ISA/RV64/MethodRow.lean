import BtcLean.Impl.ISA.RV64.MethodAppend

/-!
  # The stores of a push on RV64

  The Go compiler stores a new item in the same way in every method: the depth,
  the length and the capacity of the item, and the address after a look at the
  flag of the write barrier. The tactic here follows these stores. It starts
  behind the comparison of the depth with the capacity of the table.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open Lean
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A full table has no room for one more row. -/
theorem full_array {n : Nat} (small : n < 2 ^ 31) :
    ¬decide ((word (n + 1)).toNat ≤ (word n).toNat) = true := by
  rw [decide_eq_true_iff, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `rv_row code quiet text run b free main here F x ptr size room [facts]` follows the stores of
a push of the item `x`. The array starts at `main`. The flag of the write barrier lies `F` bytes
after the start `here` of the code. The next three arguments show that the registers hold the
item, and the facts replace other words. Afterwards `b` describes the longer stack. -/
macro (name := rvRow) "rv_row " code:ident quiet:term:max text:ident run:ident
    b:ident free:ident main:ident here:ident F:num x:term:max ptr:term:max size:term:max
    room:term:max " [" facts:Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    rv_step $text:ident $run:ident [$facts,*]
    refine StackStage.pushCount $b $code $x (by first | rfl | bv_decide) rfl fun _ w $text => ?_
    rv_step $text:ident $run:ident [times_24, by_24, Nip.below_slot $main, $facts,*]
    refine StackStage.pushSize $b w $free $code rfl $size fun _ w $text => ?_
    rv_step $text:ident $run:ident [times_24, by_24, Nip.below_slot $main, $facts,*]
    refine StackStage.pushRoom $b w $free $code rfl $room fun _ w $text => ?_
    have flag : $here + BitVec.ofNat 64 $F:num = TokenizerImages.btcdRV64Barrier := by decide
    rv_step $text:ident $run:ident []
    simp only [BitVec.reduceNeg, BitVec.reduceAdd, flag, Quiet.now $quiet w.stage.kept.frame]
    rw [ite_eq_left (by decide)]
    refine ⟨⟨by decide, ($quiet).1.mono fun _ r => r.1⟩, ?_⟩
    rv_step $text:ident $run:ident [times_24, by_24, Nip.below_slot $main, $facts,*]
    refine StackStage.pushAddress $b w $free $code rfl $ptr fun _ $b _ $text => ?_
    clear w flag))

end BtcLean.Impl.ISA.RV64.Method
