import BtcLean.Impl.ISA.RV64.EngineWitnessSigningProgress
import BtcLean.Impl.ISA.RV64.ExecuteSigningEdit
import BtcLean.Impl.ISA.Spend.TxCopyOutputSigning

/-!
  # Reading both forms of the signing method

  The same four-byte reloads serve the base mode selection and the
  independent ANYONECANPAY test.

  Checked claims:
  * The actual stored low bits characterize NONE and SINGLE.
  * The whole method word represents the original trailing byte.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script

variable {n : Nat}

private theorem readWord (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 4).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 32 <;> simp (disch := omega)

/-- The measured four-byte reload at +52 carries only the five-bit base mode. -/
theorem signingBaseMethod (slots : CloneSlots ptr n i method m) :
    readLE m (signingSP + 52) 4 = (method.toBitVec.zeroExtend 64 &&& 31) := by
  rw [readWord, slots.2.1]
  bv_decide

/-- The original spilled four-byte word still holds the complete final byte. -/
theorem signingWholeMethod (slots : CloneSlots ptr n i method m) :
    readLE m (signingSP + 272) 4 = method.toBitVec.zeroExtend 64 := by
  rw [readWord, slots.2.2.2.2.2.1]
  simp

/-- The first equality branch characterizes the independent NONE predicate. -/
theorem signingIsNone (method : UInt8) :
    (method.toBitVec.zeroExtend 64 &&& 31) = 2 ↔ Sighash.isNone method.toUInt32 = true := by
  simp only [Sighash.isNone, Sighash.baseType, beq_iff_eq, ← UInt32.toBitVec_inj,
    UInt32.toBitVec_and, UInt8.toBitVec_toUInt32]
  bv_decide

/-- The second equality branch characterizes the independent SINGLE predicate. -/
theorem signingIsSingle (method : UInt8) :
    (method.toBitVec.zeroExtend 64 &&& 31) = 3 ↔ Sighash.isSingle method.toUInt32 = true :=
  eq_comm.trans (signingSingle method)

/-- A SINGLE method cannot also designate NONE. -/
theorem signingNotNone (single : Sighash.isSingle method.toUInt32) :
    Sighash.isNone method.toUInt32 = false := by
  have masked := (signingIsSingle method).mpr single
  exact Bool.eq_false_iff.mpr fun none =>
    (by decide : (3 : Word) ≠ 2) (masked.symm.trans ((signingIsNone method).mpr none))

/-- The actual mode read selects the next instruction, still carrying
the original index and stack. -/
theorem SigningCursor.choose {z y w x : State}
    (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (loop : SigningCursor body i ptr code.length z body.inputs.val.length w)
    (test : x.pc = btcdRV64CalcSignatureHashBase + 360)
    (regs : x.regs = w.regs) (mem : x.mem = w.mem) :
    ∃ a, CheckedTrace permissions x a ∧
      a.pc = btcdRV64CalcSignatureHashBase +
        (if Sighash.isNone method.toUInt32 then 376 else
          if Sighash.isSingle method.toUInt32 then 392 else 414) ∧
      a.regs 2 = signingSP ∧ a.regs 9 = word i ∧ a.regs 27 = 0x6000 ∧ a.mem = w.mem := by
  have img := entry.signing.after (copied.kept.kept.trans loop.frame.kept)
  obtain ⟨a, path, pc, sp, _, idx, g, same⟩ :=
    signingMode img.1 img.2.1 (readable (by decide)) (by decide) loop.caller.1
      (signingBaseMethod (loop.frame.slots copied.slots))
  rw [← test, ← regs, ← mem] at path
  have none := signingIsNone method
  have single := signingIsSingle method
  simp only [none, single] at pc
  exact ⟨a, path, pc, sp, idx.trans loop.selected, g.trans loop.caller.2, same⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
