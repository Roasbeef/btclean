import BtcLean.Impl.ISA.X86.VerifyUnlockInputFrames
import BtcLean.Impl.ISA.X86.VerifyUnlockScanRecord

/-!
  # Preservation across the signing input's two scans

  Each scan preserves the caller outside its own setup and reader
  slots. Both writes use the same nested scratch limits as before.

  Checked claims:
  * The selected record and every subsequent input preserve the
    effective loop frame through the output stage.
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

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {size : hash.length = 20} {work : Nat → Fin 4 → Memory}

/-- The setup slots and repeated GetScriptOp calls are confined
to the loop's permitted area. -/
theorem ScriptPass.frame (h : ScriptPass counting i n s out) : InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, mem, pass⟩ := h.path
  have setup := (scanLocal_frame s.mem counting).1
  rw [← mem] at setup
  exact setup.trans pass.frame.loopFrame

/-- Both scans and their measured length and payload writes leave the
caller's saved values intact. -/
theorem ScriptWrites.frame (h : ScriptWrites s out i bytes data first second) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, _, count, size, payload, write, _⟩ := h
  exact count.frame.trans (size.frame.trans (payload.frame.trans write.frame))

/-- The signing script and sequence and any remaining inputs stay
within the loop's original effect bound. -/
theorem SelectedTail.frame
    (h : SelectedTail body i input hash signature size s out work scratch) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, _, script, last, tail⟩ := h
  exact script.frame.trans (last.frame.trans tail.frame)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
