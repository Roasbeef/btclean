import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeOutputDispatch

/-!
  # The RV64 call for an original output row

  The original amount and script are required for modes that
  sign all outputs and for the last output in a SINGLE vector.
  Both cases execute the same row loads.

  Checked claims:
  * The measured cursor supplies both the amount and script pointer.
  * Both cursor increments precede the linked +1168 call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
open Core.Legacy (outputCount outputValue)
open Spend
variable {tx : Tx} {input : TxIn} {coin : Coin} {size : script.length ≤ 10000}
variable [supplied : Core.CallerMemory (BitVec 64)]

omit supplied in
private theorem follow {P : State → Prop} (path : CheckedTrace permissions s t)
    (next : CheckedArrives permissions t P) : CheckedArrives permissions s P := by
  obtain ⟨out, trace, result⟩ := next
  exact ⟨out, path.trans trace, result⟩

/-- Every unsubstituted position passes the original amount and
script pointer from the current transaction to the output writer. -/
theorem Sending.rowCall (h : Sending entry body i method bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body) (valid : i < body.inputs.val.length)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (active : j < outputCount body i method.toUInt32)
    (original : ¬(isSingle method.toUInt32 ∧ j < i))
    (pos : OutputSite body i j method s) (header : HeaderAt s.mem body) :
    CheckedArrives permissions s fun t =>
      t.pc = coreRV64OutputWriterBase ∧ t.regs 1 = coreRV64SignatureHashBase + 1168 ∧
      t.regs 10 = context ∧ t.regs 11 = readLE s.mem (outputRow j) 8 ∧
      t.regs 12 = outputRow j + 8 ∧ OutputRegisters (j + 1) t.regs ∧
      Sending entry body i method bytes t ∧ t.mem = s.mem := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  obtain ⟨top, gp, tp⟩ := h.base
  obtain ⟨ctx, txreg, selected⟩ := h.args
  have bound := (active.trans_le (Core.Legacy.outputCount_valid regular)).trans_le limits.outputs
  have inc : ((word j + 1).truncate 32).signExtend 64 = word (j + 1) := by
    rw [show word j + 1 = word (j + 1) from (BitVec.ofNat_add j 1).symm]
    exact Tokenizer.extend_small (by omega)
  have next : word (40 * j) + 40 = word (40 * (j + 1)) := by
    rw [Nat.mul_add, Nat.mul_one, word, word, BitVec.ofNat_add]
    rfl
  obtain ⟨⟨⟨index, offset, sel⟩, obj, limit, neg⟩, v, path⟩ :=
    pos.select mapped ex top selected (valid.trans_le limits.inputs) active h.mode
  rw [ite_eq_right original] at path
  refine follow path ?_
  rv_window mapped ex
  rw [txreg, offset, index, inc, next]
  refine ⟨transactionRead (by decide), ?_⟩
  rw [header.outputStart]
  exact ⟨outputRead bound, _, .refl, rfl, rfl, ctx, rfl,
    (BitVec.add_assoc (0x2900000 : Word) (word (40 * j)) 8).symm,
    ⟨⟨rfl, rfl, sel⟩, obj, limit, neg⟩,
    ⟨⟨top, gp, tp⟩, h.count, h.args, h.mode, h.saved, h.writes, h.stream⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
