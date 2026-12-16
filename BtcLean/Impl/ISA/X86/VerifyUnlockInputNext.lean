import BtcLean.Impl.ISA.X86.EvalLegacyInputNext
import BtcLean.Impl.ISA.X86.VerifyUnlockInputPoint

/-!
  # The next active record or the output stage

  At the sequence return R14 contains the incremented loop index.
  The saved count still denotes the caller's entire input vector.

  Checked claims:
  * The updated writer and caller survive the count test on both
    the loop back edge and the exit to the output stage.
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

/-- The sequence return selects the next record or exits the input loop,
carrying the same accumulated signing bytes to that destination. -/
theorem InputCursor.advance (h : InputCursor body i coin hash signature j bytes s)
    (site : s.pc = coreAMD64SignatureHashBase + 947)
    (step : j ≤ body.inputs.val.length) :
    ∃ y, CheckedTrace permissions s y ∧
      y.pc = (if j < body.inputs.val.length then coreAMD64SignatureHashBase + 324
        else coreAMD64SignatureHashBase + 960) ∧
      y.mem = s.mem ∧ InputCursor body i coin hash signature j bytes y := by
  obtain ⟨sp, arg, index, script, ctx, fs, df⟩ := h.regs
  obtain ⟨_, y, path, pc, tls, mem, rsp, txPtr, r14, bx, r13⟩ :=
    nextInput (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp index
      h.count step h.source.limits.inputs (readable (by decide))
  rw [← site] at path
  have trace : CheckedTrace permissions s y := path
  exact ⟨y, trace, pc, mem, h.same mem ⟨rsp, txPtr.trans arg, r14, bx.trans script,
    r13.trans ctx, tls.trans fs, trace.direction.trans df⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
