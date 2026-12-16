import BtcLean.Impl.ISA.X86.VerifyUnlockModePoint
import BtcLean.Impl.ISA.X86.VerifyUnlockInputChoice

/-!
  # The selected script branch on the two input paths

  The isolated path saves the selected byte offset. Otherwise the
  machine tests the original checker index against the current row.

  Checked claims:
  * The resulting script choice agrees with the effective signing index.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay)
open Core.Legacy (inputCount inputSource selectedInput)

/-- Both outpoint paths reach the script test with the correct source
offset and the same original checker index and effective cursor. -/
theorem ModeCursor.choose
    (h : ModeCursor method body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + pointReturn method)
    (offset : PointOffset method i j s) (active : j < inputCount body method.toUInt32) :
    ∃ y, CheckedTrace permissions s y ∧
      y.pc = (if j = selectedInput i method.toUInt32 then coreAMD64SignatureHashBase + 397
        else coreAMD64SignatureHashBase + 720) ∧
      InputFrame s.mem y.mem ∧
      readLE y.mem (hashSP + 16) 8 = word (104 * inputSource i j method.toUInt32) ∧
      ModeCursor method body i coin hash signature j bytes y := by
  by_cases acp : anyoneCanPay method.toUInt32
  · simp only [pointReturn, PointOffset, inputCount, inputSource, selectedInput,
      ite_eq_left acp] at pc offset active ⊢
    obtain ⟨_, y, path, dst, fs, mem, regs⟩ :=
      isolatedOffset (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 h.regs.1
        (writable (by decide) (by decide))
    rw [← pc] at path
    have trace : CheckedTrace permissions s y := path
    have frame : InputFrame s.mem y.mem := by
      intro a k gap _ _
      rw [mem]
      exact (gap.storeField 4184 8 (by decide)).read_store _ _
    have changed : Scan.Framed s.mem y.mem (hashSP + 16) 8 := by
      intro a k gap
      rw [mem]
      exact gap.read_store _ _
    refine ⟨y, trace, by rw [ite_eq_left (by omega)]; exact dst, frame,
      by rw [mem, Scan.read_eight, offset], h.after frame ?_
        (h.stream.after changed (separate (by decide) (by decide) (by decide)))⟩
    obtain ⟨top, arg, idx, script, ctx, tls, df⟩ := h.regs
    exact ⟨by rw [regs, top], by rw [regs, arg], by rw [regs, idx], by rw [regs, script],
      by rw [regs, ctx], fs.trans tls, trace.direction.trans df⟩
  simp only [pointReturn, PointOffset, inputCount, inputSource, selectedInput,
    ite_eq_right acp] at pc offset active ⊢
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
  rw [if_congr (eq_comm (a := i)) rfl rfl] at dst
  refine ⟨y, trace, dst, by rw [mem]; exact .refl _, by rw [mem, offset], h.same mem ?_⟩
  obtain ⟨top, arg, idx, script, ctx, tls, df⟩ := h.regs
  exact ⟨by rw [regs, top], by rw [regs, arg], by rw [regs, idx], by rw [regs, script],
    by rw [regs, ctx], fs.trans tls, trace.direction.trans df⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
