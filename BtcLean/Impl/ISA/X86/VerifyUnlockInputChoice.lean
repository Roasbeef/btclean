import BtcLean.Impl.ISA.X86.EvalLegacyInputChoice
import BtcLean.Impl.ISA.X86.VerifyUnlockInputPoint

/-!
  # The active record and the signing record

  The caller bounds both indices. Their four-byte comparison can
  therefore be read as equality of the two natural numbers.

  Checked claims:
  * The signing input takes the script reader. All other inputs
    keep their own record offset and take the empty script arm.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

/-- The saved signing index and current R14 compare equal exactly on
the selected input. The comparison preserves the active record offset. -/
theorem InputCursor.choose (h : InputCursor body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 709)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * j))
    (active : j < body.inputs.val.length) :
    ∃ y, CheckedTrace permissions s y ∧
      y.pc = (if i = j then coreAMD64SignatureHashBase + 397 else
        coreAMD64SignatureHashBase + 720) ∧ y.mem = s.mem ∧
      readLE y.mem (hashSP + 16) 8 = word (104 * j) ∧
      InputCursor body i coin hash signature j bytes y := by
  obtain ⟨_, y, path, dst, fs, mem, regs⟩ :=
    scriptChoice (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 h.regs.1
      (readable (by decide))
  rw [← pc] at path
  have trace : CheckedTrace permissions s y := path
  have same : (word i).truncate 32 = (word j).truncate 32 ↔ i = j := by
    refine ⟨fun eq => ?_, fun eq => eq ▸ rfl⟩
    have bound := h.source.limits.inputs
    have valid := h.source.valid
    have low := congrArg BitVec.toNat eq
    simp only [word, BitVec.toNat_ofNat, BitVec.truncate, BitVec.toNat_setWidth] at low
    omega
  rw [h.flags.1, h.regs.2.2.1, if_congr same rfl rfl] at dst
  refine ⟨y, trace, dst, mem, by rw [mem, offset], h.same mem ?_⟩
  obtain ⟨top, arg, idx, script, ctx, tls, df⟩ := h.regs
  exact ⟨by rw [regs, top], by rw [regs, arg], by rw [regs, idx], by rw [regs, script],
    by rw [regs, ctx], fs.trans tls, trace.direction.trans df⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
