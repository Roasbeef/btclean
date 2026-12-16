import BtcLean.Impl.ISA.X86.VerifyUnlockModeCompact
import BtcLean.Impl.ISA.X86.VerifyUnlockModeLoops
import BtcLean.Impl.ISA.X86.VerifyUnlockScanLength

/-!
  # Writing the measured script length for a regular method

  The counting scan reaches the store with no separators to remove.

  Checked claims:
  * The exact script length and original row offset survive the checked return.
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

variable {method : UInt8}

/-- The counting loop's zero separator result gives the exact original
length. The helper returns with both local references still in place. -/
theorem ModeCursor.scriptLength
    (h : ModeCursor method body i coin hash signature j bytes s)
    (prior : ModePass true i j (Spend.keyHashCode hash signature).length start s)
    (fits : bytes.length + 3 < 2 ^ 64) (scratch : Memory) :
    let n := (Spend.keyHashCode hash signature).length
    ∃ call out, InputLength s call out (coreAMD64SignatureHashBase + 553) n bytes scratch scratch ∧
      out.pc = coreAMD64SignatureHashBase + 553 ∧
      readLE out.mem (hashSP + 16) 8 = word (104 * i) ∧
      readLE out.mem (hashSP + 8) 8 = scriptCode ∧
      (out.regs 5 = hashSP + 156 ∧ out.regs 12 = hashSP + 168) ∧
      ModeCursor method body i coin hash signature j
        (bytes ++ CompactSize.encode (UInt64.ofNat n)) out := by
  intro n
  obtain ⟨top, arg, idx, bx, ctx, _, _⟩ := h.regs
  have regs : ScanRegs s.regs hashSP scriptCode transaction writerContext (word j) false :=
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
