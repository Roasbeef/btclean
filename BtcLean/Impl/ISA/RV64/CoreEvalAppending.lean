import BtcLean.Impl.ISA.RV64.CoreEvalFixed
import BtcLean.Impl.ISA.Cells

/-!
  # The memory while an element is added on RV64

  EvalScript has five places that add an element to the script stack. All of
  them copy a byte vector to the place behind the last header. This lists
  the words that their code reads.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

/-- The place of the element number `n`. -/
abbrev placeAt (out : Word) (n : Nat) : Word := out + word (24 * n)

/-- The words that the code reads. The stack has `n` elements and a block
for `cap` headers at `out`. The vector with its header at `item` holds `len`
bytes at `ptr`. -/
structure Appending (p : Permissions) (E : EvalCall) (out : Word) (cap n : Nat) (item ptr : Word)
    (len : Nat) (m : Memory) : Prop where
  /-- The code is mapped. -/
  linked : Linked p m
  /-- The local variables. -/
  cells : Cells m E.sp E.cells
  /-- The first header. -/
  begin_ : readLE m E.vec 8 = out
  /-- The end of the headers. -/
  last : readLE m (E.vec + 8#64) 8 = placeAt out n
  /-- The end of the block for headers. -/
  stop : readLE m (E.vec + 16#64) 8 = out + word (24 * cap)
  /-- The start of the new contents. -/
  source : readLE m item 8 = ptr
  /-- Their end. -/
  sourceEnd : readLE m (item + 8#64) 8 = ptr + word len
  /-- The constant for the number of headers. -/
  ratio : readLE m thirdAt 8 = third

end BtcLean.Impl.ISA.RV64.CoreEval
