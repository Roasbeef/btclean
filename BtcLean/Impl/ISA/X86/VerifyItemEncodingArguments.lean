import BtcLean.Impl.ISA.X86.VerifyItemEncodingReady
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReads
import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingFields

/-!
  # The real execution supplies the signature checker and error frame with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The signature encoding call uses the actual vectors, flags and status.
  * Its strict predicate and the original interpreter text are loaded.
  * The caller supplies every saved slot needed by a DER error return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Encoding

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

variable {call builder fin checked origin : State}

/-- The original flagged caller, measured stack and image supply the
actual encoding request and the address of the public-key operand. -/
theorem ItemEncodingReady.input
    (h : ItemEncodingReady hash signature key ptr address array buffer last s t done out first)
    (size : hash.length = 20) (limit : signature.length ≤ 520)
    (mask : last.regs 13 = Eval.Consensus.argument flags) :
    ItemEncodingInput flags signature key array ptr address first ∧
      first.regs 12 = array + 24 ∧ Source hash first.mem := by
  obtain ⟨_, _, _, b⟩ := h.returned.scan.built
  have src := h.reads.source h.returned.source
  have vectors := b.pushed.returned.vectors
  exact ⟨⟨h.pc, h.frame, (h.saved 5 (by decide)).trans vectors.1,
    (h.saved 13 (by decide)).trans mask, (h.saved 14 (by decide)).trans
      b.pushed.returned.outputs.1, h.stack, limit, src.checkSigCode size,
    (src.encoding size).1, strictText src size⟩,
    (h.saved 12 (by decide)).trans vectors.2, src⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
