import BtcLean.Impl.ISA.X86.EvalLegacyScanLength
import BtcLean.Impl.ISA.X86.VerifyUnlockScanLoops

/-!
  # The length between the two selected scans

  The first loop reaches the length call with zero separators.
  The CompactSize writer preserves both references for the next loop.

  Checked claims:
  * The caller appends the actual length and returns with the same
    saved pointer, record offset and reference registers.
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

/-- A single pushed link is inside the permitted loop area and below
the live SHA receiver. -/
theorem inputLinkFrame (m : Memory) (link : Word) :
    let heap := storeLE 8 m writerLink link
    InputFrame m heap ∧ Scan.Framed m heap writerLink 632 := by
  refine ⟨fun a k lo _ _ => (lo.storeField 4160 8 (by decide)).read_store _ _, ?_⟩
  intro a k gap
  exact (gap.storeField 0 8 (by decide)).read_store _ _

/-- The counting loop's zero separator result gives the exact original
length. The helper returns with both local references still in place. -/
theorem InputCursor.scriptLength
    (h : InputCursor body i coin hash signature i bytes s)
    (prior : ScriptPass true i (Spend.keyHashCode hash signature).length start s)
    (fits : bytes.length + 3 < 2 ^ 64) (scratch : Memory) :
    let n := (Spend.keyHashCode hash signature).length
    ∃ call out, InputLength s call out (coreAMD64SignatureHashBase + 553) n bytes scratch scratch ∧
      out.pc = coreAMD64SignatureHashBase + 553 ∧
      readLE out.mem (hashSP + 16) 8 = word (104 * i) ∧
      readLE out.mem (hashSP + 8) 8 = scriptCode ∧
      (out.regs 5 = hashSP + 156 ∧ out.regs 12 = hashSP + 168) ∧
      InputCursor body i coin hash signature i (bytes ++ CompactSize.encode (UInt64.ofNat n))
        out := by
  intro n
  obtain ⟨top, arg, idx, bx, ctx, _, _⟩ := h.regs
  have regs : ScanRegs s.regs hashSP scriptCode transaction writerContext (word i) false :=
    ⟨top, prior.refs.1, prior.refs.2, idx, arg, bx, ctx⟩
  obtain ⟨size, len, _⟩ := h.source.inlineCode
  obtain ⟨_, call, path, pc, fs, mem, sp, obj, count, saved, bp, it, writer, r14, txPtr⟩ :=
    scanLength (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 regs
      (prior.count rfl) len size (readable (by decide)) (writable (by decide) (by decide))
      (by decide)
  have site : s.pc = coreAMD64SignatureHashBase + 531 := prior.pc
  rw [← site] at path
  have frame := inputLinkFrame s.mem (coreAMD64SignatureHashBase + 553)
  change call.mem = storeLE 8 s.mem writerLink (coreAMD64SignatureHashBase + 553) at mem
  rw [← mem] at frame
  have link : readLE call.mem writerLink 8 = coreAMD64SignatureHashBase + 553 := by
    rw [mem, Scan.read_eight]
  obtain ⟨out, run, back, effect, live⟩ :=
    h.compact path pc fs sp link (by decide) obj count ⟨txPtr, r14, saved, writer⟩ frame.1
      frame.2 (by omega) fits scratch scratch
  obtain ⟨_, exit⟩ := run.2.2.1.exit
  refine ⟨call, out, run, back, ?_, ?_,
    ⟨exit.kept.2.1.trans bp, exit.kept.2.2.1.trans it⟩, live⟩
  · rw [effect _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), mem,
      DisjointRead.read_store (separate (by decide) (by decide) (by decide)), prior.offset]
  rw [effect _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), mem,
    DisjointRead.read_store (separate (by decide) (by decide) (by decide)), prior.span.1]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
