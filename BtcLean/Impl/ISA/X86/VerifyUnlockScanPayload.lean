import BtcLean.Impl.ISA.X86.EvalLegacyScanPayload
import BtcLean.Impl.ISA.X86.VerifyUnlockScanLength

/-!
  # The selected signing script reaches the receiver

  The payload call uses the original base pointer and the end
  iterator left by the second pass. Both refer to the signing script.

  Checked claims:
  * The measured payload agrees byte for byte with the independent
    processed P2PKH script, and the active offset survives the call.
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

/-- The final iterator names the full payload, including every push
byte, and the writer returns at the original sequence load. -/
theorem InputCursor.scriptPayload
    (h : InputCursor body i coin hash signature i bytes s)
    (prior : ScriptPass false i (Spend.keyHashCode hash signature).length start s)
    (fits : bytes.length + (Spend.keyHashCode hash signature).length < 2 ^ 64)
    (scratch : Memory) :
    let code := Spend.keyHashCode hash signature
    ∃ out, InputWrite s out i (coreAMD64SignatureHashBase + 903) bytes code scratch ∧
      readLE out.mem (hashSP + 16) 8 = word (104 * i) ∧
      InputCursor body i coin hash signature i (bytes ++ code) out := by
  intro code
  obtain ⟨top, arg, idx, bx, ctx, _, _⟩ := h.regs
  have regs : ScanRegs s.regs hashSP scriptCode transaction writerContext (word i) false :=
    ⟨top, prior.refs.1, prior.refs.2, idx, arg, bx, ctx⟩
  obtain ⟨size, len, _⟩ := h.source.inlineCode
  obtain ⟨_, call, path, pc, fs, mem, sp, obj, ptr, count, saved, writer, r14, txPtr⟩ :=
    scanPayload (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 regs
      len size prior.span.1 prior.span.2 (readable (by decide)) (readable (by decide))
      (writable (by decide) (by decide)) (by decide)
  have site : s.pc = coreAMD64SignatureHashBase + 856 := prior.pc
  rw [← site] at path
  have frame := inputLinkFrame s.mem (coreAMD64SignatureHashBase + 903)
  change call.mem = storeLE 8 s.mem writerLink (coreAMD64SignatureHashBase + 903) at mem
  rw [← mem] at frame
  have port : InputPort s call i (coreAMD64SignatureHashBase + 903) bytes code := by
    refine h.prepare path pc fs sp ?_ (by decide) obj ⟨txPtr, r14, saved, writer⟩
      frame.1 frame.2 ?_ ?_ ?_ ?_
    · rw [mem, Scan.read_eight]
    all_goals rw [ptr, count]
    · rcases len with width | width <;> rw [width] <;> exact readable (by decide)
    · rcases len with width | width <;> rw [width] <;>
        exact separate (by decide) (by decide) (by decide)
    · rcases len with width | width <;> rw [width] <;>
        exact separate (by decide) (by decide) (by decide)
    exact ShaReply.reads rfl (by dsimp only [code]; omega)
      (h.source.after frame.1.span).script.contents
  obtain ⟨⟨out, got⟩, every⟩ := h.respond port fits scratch
  obtain ⟨receipt, live⟩ := every out got
  refine ⟨out, ⟨call, port, receipt⟩, ?_, live⟩
  rw [receipt.frame _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), mem,
    DisjointRead.read_store (separate (by decide) (by decide) (by decide)), prior.offset]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
