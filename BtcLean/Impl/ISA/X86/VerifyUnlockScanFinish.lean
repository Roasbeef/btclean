import BtcLean.Impl.ISA.X86.EvalLegacyScanDone
import BtcLean.Impl.ISA.X86.VerifyUnlockScanRead

/-!
  # A checked end-of-script read

  Each pass makes a final call with an empty suffix. Its false
  return leaves the iterator at the script end.

  Checked claims:
  * The linked empty-suffix call restores the original writer and
    loop registers. The counting pass reports zero separators.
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

/-- One scan from its initial cursor to the end. The actual linked
trace includes every GetScriptOp call and the terminating test. -/
structure ScanPass (i : Nat) (counting : Bool) (n : Nat) (s out : State) : Prop where
  /-- The complete trace consists of checked instruction steps. -/
  path : CheckedTrace permissions s out
  /-- The branch resumes at the correct join point. -/
  site : out.pc = coreAMD64SignatureHashBase + scanDone counting
  /-- The original TLS base has survived. -/
  tls : out.fsBase = s.fsBase
  /-- Both passes restore the script and context registers. -/
  regs : ScanRegs out.regs hashSP scriptCode transaction writerContext (word i) false
  /-- All reads outside the reader's local effect are unchanged. -/
  frame : ScanFrame s.mem out.mem
  /-- The final cursor is the script's actual end pointer. -/
  cursor : readLE out.mem (hashSP + 168) 8 = lockAt n
  /-- Only the counting pass returns a number of separators. -/
  count : counting = true → out.regs 2 = 0

/-- The empty suffix terminates either scan. The first returns a zero
separator count, and the second leaves the exact end cursor. -/
theorem IndexedScan.finish
    (h : IndexedScan body i j coin hash signature counting
      (Spend.keyHashCode hash signature).length s)
    (reader : ∃ out, ScanRead j counting (Spend.keyHashCode hash signature)
      (Spend.keyHashCode hash signature).length s out) :
    ∃ out, ScanPass j counting (Spend.keyHashCode hash signature).length s out := by
  obtain ⟨back, last⟩ := reader
  have result := last.result
  rw [List.drop_length, Core.ReadResult, Scan.read] at result
  obtain ⟨empty, _, cursor⟩ := result
  have source := h.source.after last.frame.loopFrame.span
  obtain ⟨_, out, path, pc, fs, mem, regs, count⟩ :=
    endScan (f := back.flags) (fs := back.fsBase) source.text.1 source.text.2 last.regs empty
      (fun pass => last.frame.slots.2.2.trans (h.spill pass)) (readable (by decide))
  rw [← last.site] at path
  refine ⟨out, last.path.trans path, pc, fs.trans last.tls, regs,
    by rw [mem]; exact last.frame, ?_, count⟩
  rw [mem, cursor, show word (Core.failedAdvance []) = 0 from rfl, VectorFrame.addZero]

/-- The empty suffix terminates either scan. The first returns a zero
separator count, and the second leaves the exact end cursor. -/
theorem ScanAt.finish
    (h : ScanAt body i coin hash signature counting (Spend.keyHashCode hash signature).length s) :
    ∃ out, ScanPass i counting (Spend.keyHashCode hash signature).length s out :=
  h.indexed.finish h.read

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
