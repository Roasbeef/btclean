import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptRead

/-!
  # Live state for the two RV64 script passes

  Each pass keeps the script address in x25, the inline capacity
  in x23 and a zero separator count in x26. The count call and each
  parser invocation must also preserve the original row offset.

  Checked claims:
  * The signing cursor survives the checked parser return.
  * The second scan starts with the count already in the stream.
  * The stored offset remains usable by the sequence writer.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


/-- These are the registers common to both script passes. -/
def ScanRegs (base : Word) (q : Nat → Word) : Prop :=
  q 8 = checkFrame + 56 ∧ q 23 = 28 ∧ q 25 = base ∧ q 26 = 0

/-- Both passes operate at the selected index with the row offset
saved below the other signing locals. -/
structure ScanLive (base : Word) (entry : State) (body : TxBody) (i : Nat)
    (bytes : List UInt8) (s : State) : Prop where
  /-- The complete input cursor belongs to the selected row. -/
  live : InputCursor entry body i i bytes s
  /-- The following sequence uses this same row. -/
  slot : readLE s.mem hashFrame 8 = word (104 * i)
  /-- The script start and zero separator count remain live. -/
  regs : ScanRegs base s.regs

/-- The callee-save convention covers all extra scan registers. -/
theorem ScanRegs.kept (regs : ScanRegs base r) (save : ParserKept r q) : ScanRegs base q := by
  unfold ParserKept at save
  simpa (disch := decide) only [ScanRegs, save] using regs

/-- Steps that change only volatile registers preserve the full scan. -/
theorem ScanLive.move (h : ScanLive base entry body i bytes s)
    (regs : InputRegs entry.regs i i t.regs) (held : ScanRegs base t.regs) (mem : t.mem = s.mem) :
    ScanLive base entry body i bytes t :=
  ⟨⟨regs, by rw [mem]; exact h.live.saved, by rw [mem]; exact h.live.slots,
    by rw [mem]; exact h.live.writes, by rw [mem]; exact h.live.stream⟩,
    mem ▸ h.slot, held⟩

/-- The linked parser changes its scratch and two local references,
preserving every part of the live signing state. -/
theorem ScanLive.read (h : ScanLive base entry body i bytes s)
    (held : ParserKept s.regs t.regs) (keep : scanArea.Preserved 112 s.mem t.mem) :
    ScanLive base entry body i bytes t := by
  obtain ⟨changes, slot, frame⟩ := scanChanges keep
  exact ⟨h.live.advance held changes (h.live.stream.after frame (away (by decide))),
    slot.trans h.slot, h.regs.kept held⟩

/-- The completed CompactSize call changes the stream prefix while
preserving the selected row, object and scan registers. -/
theorem ScanLive.count {result : List UInt8} {link : Word} (h : ScanLive base entry body i bytes s)
    (post : CompactPost s link result t) : ScanLive base entry body i result t :=
  ⟨h.live.advance post.kept post.changes.inputs post.stream,
    (post.changes _ _ (away (by decide)) (away (by decide))).trans h.slot,
    h.regs.kept post.kept⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
