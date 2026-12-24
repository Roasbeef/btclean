import BtcLean.Impl.ISA.RV64.LegacyEditHeader

/-!
  # The edited copy at the allocation of the digest

  This module states the registers, the records and the slice headers after
  all edits.

  Checked claims:
  * The base type word is two exactly for SIGHASH_NONE and three exactly for
    SIGHASH_SINGLE.
  * The two base types exclude each other.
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

/-- The copy after all edits, at the allocation of the result. -/
structure Signed (c : Copy) (m : Memory) (i : Nat) (ptr len g : Word) (method : UInt8)
    (t : State) : Prop where
  /-- Execution is at the allocation. -/
  pc : t.pc = btcdRV64CalcSignatureHashBase + 460
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- Only the headers and the records changed. -/
  writes : Changes c.edits m t.mem
  /-- The records of this hash type. -/
  rows : Rows c m i ptr len (isSingle method.toUInt32 && !isNone method.toUInt32)
    (isNone method.toUInt32 || isSingle method.toUInt32) t.mem
  /-- The first input pointer that the copy keeps. -/
  ins : readLE t.mem (c.sp + 80) 8 =
    if anyoneCanPay method.toUInt32 then c.ins + word (8 * i) else c.ins
  /-- The number of inputs that the copy keeps. -/
  numIn : readLE t.mem (c.sp + 88) 8 =
    if anyoneCanPay method.toUInt32 then 1 else word c.numIn
  /-- The number of outputs that the copy keeps. -/
  numOut : readLE t.mem (c.sp + 112) 8 = word (keptOutputs c i method)

/-- The mode word is two exactly for SIGHASH_NONE. -/
theorem mode_none (method : UInt8) :
    method.toBitVec.zeroExtend 64 &&& 31 = (2 : Word) ↔ isNone method.toUInt32 = true := by
  simp only [isNone, baseType, beq_iff_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and,
    UInt8.toBitVec_toUInt32]
  bv_decide

/-- The mode word is three exactly for SIGHASH_SINGLE. -/
theorem mode_single (method : UInt8) :
    method.toBitVec.zeroExtend 64 &&& 31 = (3 : Word) ↔ isSingle method.toUInt32 = true :=
  eq_comm.trans (signingSingle method)

/-- The two base types exclude each other. -/
theorem none_single (method : UInt8) (none : isNone method.toUInt32 = true) :
    isSingle method.toUInt32 = false := by
  simp only [isNone, isSingle, beq_iff_eq, beq_eq_false_iff_ne] at none ⊢
  rw [none]
  decide

end BtcLean.Impl.ISA.RV64.Legacy
