import BtcLean.Impl.ISA.RV64.CoreEvalAppending

/-!
  # The ranges of an added element on RV64

  The place of the new header, the header of the stack and the header of the
  vector to be copied do not overlap. This lists what the code needs to know
  about them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

/-- The ranges that the code uses when the block for headers has room. -/
structure AppendRoom (p : Permissions) (E : EvalCall) (out : Word) (cap n : Nat) (item : Word) :
    Prop where
  /-- The frame. -/
  room : Room p 65776 1744 0 E.sp
  /-- There is room. -/
  some : placeAt out n ≠ out + word (24 * cap)
  /-- The new header can be written. -/
  write : Span p.writable (placeAt out n) 24
  /-- It is aligned. -/
  even : (placeAt out n).toNat % 8 = 0
  /-- It is not in the frame. -/
  frame : Apart E.range (placeAt out n, 24)
  /-- It is not in the header of the stack. -/
  vec : Apart (E.vec, 24) (placeAt out n, 24)
  /-- It is not in the header of the vector. -/
  itemPlace : Apart (placeAt out n, 24) (item, 24)
  /-- It is not in the constant. -/
  ratio : Apart (placeAt out n, 24) (thirdAt, 8)
  /-- The header of the stack can be read. -/
  vecRead : Span p.readable E.vec 24
  /-- It can be written. -/
  vecWrite : Span p.writable E.vec 24
  /-- It is aligned. -/
  vecEven : E.vec.toNat % 8 = 0
  /-- It is not in the frame. -/
  vecFrame : Apart E.range (E.vec, 24)
  /-- It is not in the constant. -/
  vecRatio : Apart (E.vec, 24) (thirdAt, 8)
  /-- The header of the vector can be read. -/
  itemRead : Span p.readable item 24
  /-- It is aligned. -/
  itemEven : item.toNat % 8 = 0
  /-- The constant can be read. -/
  ratioRead : DataAccess p.readable thirdAt 8

end BtcLean.Impl.ISA.RV64.CoreEval
