import BtcLean.Impl.ISA.X86.VerifyUnlockModePass
import BtcLean.Impl.ISA.X86.VerifyUnlockScanLoops

/-!
  # Starting both indexed script scans

  The first loop counts separators. The second loop reloads the script
  pointer and determines the range to pass to the writer.

  Checked claims:
  * Both measured starts reach the corresponding checked scan returns.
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

/-- At the signing input the first loop counts separators in the whole
processed script and resumes at the length calculation. -/
theorem ModeCursor.countScript
    (h : ModeCursor method body i coin hash signature j bytes s)
    (site : s.pc = coreAMD64SignatureHashBase + 397)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * i)) :
    ∃ out, ModePass true i j (Spend.keyHashCode hash signature).length s out ∧
      ModeCursor method body i coin hash signature j bytes out := by
  obtain ⟨sp, arg, idx, bx, ctx, _, _⟩ := h.regs
  obtain ⟨len, small, _⟩ := h.source.inlineCode
  obtain ⟨_, y, path, pc, fs, mem, regs, count⟩ :=
    startCountScan (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp bx ctx
      small len (readable (by decide)) (readable (by decide))
      (writable (by decide) (by decide))
  rw [← site] at path
  rw [arg, idx] at regs
  exact h.readScript (counting := true) offset (by intro impossible; contradiction) path pc
    fs mem regs (fun _ => count)

/-- After the length writer the caller starts at the saved pointer,
reads the same complete script and resumes at the final span test. -/
theorem ModeCursor.spanScript
    (h : ModeCursor method body i coin hash signature j bytes s)
    (site : s.pc = coreAMD64SignatureHashBase + 553)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * i))
    (saved : readLE s.mem (hashSP + 8) 8 = scriptCode)
    (refs : s.regs 5 = hashSP + 156 ∧ s.regs 12 = hashSP + 168) :
    ∃ out, ModePass false i j (Spend.keyHashCode hash signature).length s out ∧
      ModeCursor method body i coin hash signature j bytes out := by
  obtain ⟨sp, arg, idx, bx, ctx, _, _⟩ := h.regs
  have regs : ScanRegs s.regs hashSP scriptCode transaction writerContext (word j) false :=
    ⟨sp, refs.1, refs.2, idx, arg, bx, ctx⟩
  obtain ⟨_, y, path, pc, fs, mem, after⟩ :=
    startWriteScan (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 regs
      saved (readable (by decide)) (writable (by decide) (by decide))
  rw [← site] at path
  exact h.readScript (counting := false) offset (fun _ => saved) path pc fs mem after
    (by intro impossible; contradiction)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
