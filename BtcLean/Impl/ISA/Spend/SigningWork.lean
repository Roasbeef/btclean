import BtcLean.Impl.ISA.Spend.BodyFull
import BtcLean.Impl.ISA.Spend.BodySpan
import BtcLean.Impl.ISA.Spend.SigningMode
import BtcLean.Impl.ISA.Spend.SigningRows

/-!
  # The edited transaction inside calcSignatureHash

  The copy is complete once both loops are done and its header describes the
  inputs and outputs that the hash type keeps. This module states what the
  routine then has in memory. Both 64-bit targets use the same layout.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

/-- The working copy `c` of the transaction `tx` after all edits. The memory
`m` is the one before the copy, `mid` the one before the edits and `heap` the
one after them. The property `Q` holds for every byte of the copy. -/
structure Worked (Q : Word → Prop) (m mid heap : Memory) (tx work : Word) (c : Copy)
    (index : Nat) (code : Script) (method : UInt8) (ptr : Word) : Prop where
  /-- The number of inputs. -/
  numIn : c.numIn = count m (tx + 8)
  /-- The number of outputs. -/
  numOut : c.numOut = count m (tx + 32)
  /-- The header of the copy. -/
  header : Span Q work 64
  /-- The table of input pointers. -/
  ins : Span Q c.ins (8 * c.numIn)
  /-- The table of output pointers. -/
  outs : Span Q c.outs (8 * c.numOut)
  /-- The input records. -/
  inRow : Span Q c.inRow (96 * c.numIn)
  /-- The output records. -/
  outRow : Span Q c.outRow (32 * c.numOut)
  /-- Each input pointer leads to its record. -/
  slotsIn : ∀ j < c.numIn, readLE heap (c.ins + word (8 * j)) 8 = c.input j
  /-- Each output pointer leads to its record. -/
  slotsOut : ∀ j < c.numOut, readLE heap (c.outs + word (8 * j)) 8 = c.output j
  /-- The input records were copies before the edits. -/
  input : ∀ j < c.numIn, ∀ i < 96,
    mid (c.input j + word i) = m (entry m (tx + 8) j + word i)
  /-- The output records were copies before the edits. -/
  output : ∀ j < c.numOut, ∀ i < 32,
    mid (c.output j + word i) = m (entry m (tx + 32) j + word i)
  /-- The edited records. -/
  rows : Rows c mid index ptr (word code.code.val.length)
    (isSingle method.toUInt32 && !isNone method.toUInt32)
    (isNone method.toUInt32 || isSingle method.toUInt32) heap
  /-- The version. -/
  version : (readLE heap work 8).truncate 32 = (readLE m tx 8).truncate 32
  /-- The lock time. -/
  lockTime : (readLE heap (work + 56) 8).truncate 32 = (readLE m (tx + 56) 8).truncate 32
  /-- The first input pointer that the copy keeps. -/
  firstIn : readLE heap (work + 8) 8 =
    if anyoneCanPay method.toUInt32 then c.ins + word (8 * index) else c.ins
  /-- The number of inputs that the copy keeps. -/
  lenIn : readLE heap (work + 16) 8 =
    if anyoneCanPay method.toUInt32 then 1 else word c.numIn
  /-- The table of output pointers is in the header. -/
  firstOut : readLE heap (work + 32) 8 = c.outs
  /-- The number of outputs that the copy keeps. -/
  lenOut : readLE heap (work + 40) 8 = word (keptOutputs c index method)
  /-- The script code. -/
  script : Span Q ptr code.code.val.length
  /-- The bytes of the script code. -/
  bytes : ∀ i (hi : i < code.code.val.length), heap (ptr + word i) = code.code.val[i].toBitVec
  /-- The locking scripts of the original transaction. -/
  lock : ∀ j < c.numOut, Span Q (readLE m (entry m (tx + 32) j + 8) 8)
    (count m (entry m (tx + 32) j + 8))
  /-- They are unchanged. -/
  same : ∀ j < c.numOut, ∀ i < count m (entry m (tx + 32) j + 8),
    heap (readLE m (entry m (tx + 32) j + 8) 8 + word i) =
      m (readLE m (entry m (tx + 32) j + 8) 8 + word i)
  /-- The signed input exists. -/
  valid : index < c.numIn
  /-- SIGHASH_SINGLE has an output for the signed input. -/
  regular : ¬(isSingle method.toUInt32 = true ∧ c.numOut ≤ index)

end BtcLean.Impl.ISA.Spend.Signing
