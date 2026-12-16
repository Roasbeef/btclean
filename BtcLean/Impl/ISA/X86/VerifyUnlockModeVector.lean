import BtcLean.Impl.ISA.X86.VerifyUnlockModeStart
import BtcLean.Impl.ISA.X86.VerifyUnlockInputAddress
import BtcLean.Impl.ISA.X86.EvalLegacyModeId
import BtcLean.Impl.ISA.X86.EvalLegacyModeIndex

/-!
  # Effective and original input indices at the outpoint writer

  Checked claims:
  * The saved mask selects an instruction path with the original table in RAX.
  * The signed byte offset is in R12 for the isolated path and on the
    stack for the full-vector path.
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

variable {method : UInt8} {body : TxBody}

open BtcLean.Script.Sighash (anyoneCanPay)
open Core.Legacy (inputSource)

/-- The byte offset used by the output-number copy is the same offset
as the first call's row, in the branch-specific save location. -/
def PointOffset (method : UInt8) (i j : Nat) (s : State) : Prop :=
  (if anyoneCanPay method.toUInt32 then s.regs 12 else readLE s.mem (hashSP + 16) 8) =
    word (104 * inputSource i j method.toUInt32)

/-- The branch from +324 loads the transaction vector and retains its cursor. -/
theorem ModeCursor.vector
    (h : ModeCursor method body i coin hash signature j bytes s)
    (site : s.pc = coreAMD64SignatureHashBase + 324) :
    ∃ y, CheckedTrace permissions s y ∧ y.pc = coreAMD64SignatureHashBase + idSite method ∧
      y.mem = s.mem ∧ y.regs 0 = 0x2500000 ∧
      ModeCursor method body i coin hash signature j bytes y := by
  obtain ⟨sp, arg, index, script, ctx, fs, df⟩ := h.regs
  obtain ⟨_, _, _, _, mask, _⟩ := h.flags
  obtain ⟨_, y, path, pc, tls, mem, vec, rsp, txPtr, r14, bx, r13⟩ :=
    modeHead (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp arg mask
      (readable (by decide)) (readable (by decide))
  rw [← site] at path
  have trace : CheckedTrace permissions s y := path
  exact ⟨y, trace, pc, mem, vec.trans h.source.fields.2.inputStart,
    h.same mem ⟨rsp, txPtr, r14.trans index, bx.trans script, r13.trans ctx,
      tls.trans fs, trace.direction.trans df⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
