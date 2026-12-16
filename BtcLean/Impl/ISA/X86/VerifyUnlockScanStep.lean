import BtcLean.Impl.ISA.X86.EvalLegacyScanAgain
import BtcLean.Impl.ISA.X86.VerifyUnlockScanRead

/-!
  # An entire signing token advances both passes

  The reader's output supplies both the nonseparator opcode and
  the new cursor. A push therefore advances over its whole payload.

  Checked claims:
  * Each successful nonseparator token reaches the exact suffix
    determined by the independent parser.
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

/-- Both passes read the next complete nonseparator token and advance
by its actual size. The saved receiver survives the same read. -/
theorem IndexedScan.step {tok : Script.Token} {rest : List UInt8}
    (h : IndexedScan body i j coin hash signature counting pos s)
    (reader : ∃ out, ScanRead j counting (Spend.keyHashCode hash signature) pos s out)
    (lt : pos < (Spend.keyHashCode hash signature).length)
    (read : Script.Token.read (Spend.keyHashCode hash signature)[pos]
      ((Spend.keyHashCode hash signature).drop (pos + 1)) = some (tok, rest))
    (skip : tok.opcode ≠ 171) :
    ∃ y, CheckedTrace permissions s y ∧ ScanFrame s.mem y.mem ∧ y.fsBase = s.fsBase ∧
      IndexedScan body i j coin hash signature counting
        ((Spend.keyHashCode hash signature).length - rest.length) y := by
  obtain ⟨out, step⟩ := reader
  have result := step.result
  rw [List.drop_eq_getElem_cons lt, Core.ReadResult, Scan.read, read] at result
  obtain ⟨ok, opcode, cursor⟩ := result
  have source := h.source.after step.frame.loopFrame.span
  obtain ⟨len, small, _⟩ := source.inlineCode
  obtain ⟨_, y, path, pc, tls, mem, regs, count⟩ :=
    scanAgain (f := out.flags) (fs := out.fsBase) source.text.1 source.text.2 step.regs
      len small ok opcode skip (readable (by decide)) (readable (by decide))
  rw [← step.site] at path
  have frame : ScanFrame s.mem y.mem := by rw [mem]; exact step.frame
  have seg := tls.trans step.tls
  refine ⟨y, step.path.trans path, frame, seg, h.source.after frame.loopFrame.span, pc,
    regs, seg.trans h.tls, Nat.sub_le _ _, ?_, count, fun pass => ?_⟩
  · rw [mem, cursor, (Spend.tokenCursor lt read).1, lockAt_add]
  rw [frame.slots.2.2, h.spill pass]

/-- Both passes read the next complete nonseparator token and advance
by its actual size. The saved receiver survives the same read. -/
theorem ScanAt.step {tok : Script.Token} {rest : List UInt8}
    (h : ScanAt body i coin hash signature counting pos s)
    (lt : pos < (Spend.keyHashCode hash signature).length)
    (read : Script.Token.read (Spend.keyHashCode hash signature)[pos]
      ((Spend.keyHashCode hash signature).drop (pos + 1)) = some (tok, rest))
    (skip : tok.opcode ≠ 171) :
    ∃ y, CheckedTrace permissions s y ∧ ScanFrame s.mem y.mem ∧ y.fsBase = s.fsBase ∧
      ScanAt body i coin hash signature counting
        ((Spend.keyHashCode hash signature).length - rest.length) y := by
  obtain ⟨y, path, frame, fs, next⟩ := h.indexed.step h.read lt read skip
  exact ⟨y, path, frame, fs, next.equal⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
