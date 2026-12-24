import BtcLean.Impl.ISA.RV64.ExecuteSigningAnyone
import BtcLean.Impl.ISA.RV64.ExecuteSigningAnyoneStore
import BtcLean.Impl.ISA.RV64.ExecuteSigningEdit
import BtcLean.Impl.ISA.RV64.ExecuteSigningMode
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelect
import BtcLean.Impl.ISA.RV64.LegacyRows

/-!
  # The header words that select the edits in RV64 calcSignatureHash

  The frame holds the two slice headers of the copy, the base type and the
  whole hash type. The edits read these words and write only the slice headers
  and the records.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt pass)
open BtcLean.Script.Sighash

variable {p : Permissions} {c : Copy} {m heap : Memory} {i : Nat} {ptr len cap g : Word}
  {method : UInt8} {s t : State}

/-- The frame words that select and feed the edits. -/
structure Header (c : Copy) (method : UInt8) (m : Memory) : Prop where
  /-- The input table. -/
  ins : readLE m (c.sp + 80) 8 = c.ins
  /-- The number of inputs. -/
  numIn : readLE m (c.sp + 88) 8 = word c.numIn
  /-- The capacity of the input table. -/
  capIn : readLE m (c.sp + 96) 8 = word c.numIn
  /-- The output table. -/
  outs : readLE m (c.sp + 104) 8 = c.outs
  /-- The number of outputs. -/
  numOut : readLE m (c.sp + 112) 8 = word c.numOut
  /-- The capacity of the output table. -/
  capOut : readLE m (c.sp + 120) 8 = word c.numOut
  /-- The base type of the hash type. -/
  mode : readLE m (c.sp + 52) 4 = method.toBitVec.zeroExtend 64 &&& 31
  /-- The hash type. -/
  kind : readLE m (c.sp + 272) 4 = method.toBitVec.zeroExtend 64

/-- The ranges that the edits write: the two slice headers of the copy and the
records. -/
def Copy.edits (c : Copy) : List (Word × Nat) := (c.sp + 80, 24) :: (c.sp + 112, 8) :: c.rows

/-- The number of outputs that the hash type keeps. -/
def keptOutputs (c : Copy) (i : Nat) (method : UInt8) : Nat :=
  if isNone method.toUInt32 then 0 else if isSingle method.toUInt32 then i + 1 else c.numOut

end BtcLean.Impl.ISA.RV64.Legacy
