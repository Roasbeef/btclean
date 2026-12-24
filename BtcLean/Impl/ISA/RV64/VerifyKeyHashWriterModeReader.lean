import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModePoint
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptLive

/-!
  # The two RV64 reader passes at distinct effective positions

  The selected original row supplies the sequence even if its
  script is the only script the serializer will visit.

  Checked claims:
  * Both register-only steps and parser writes preserve the original offset.
  * The measured count reply changes only the allowed frame and SHA prefix.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {base : Word}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

/-- The selected input retains its original byte offset alongside
the effective record position throughout both script passes. -/
structure Reader (base : Word) (entry : State) (body : TxBody) (i j : Nat) (method : UInt8)
    (bytes : List UInt8) (s : State) : Prop where
  /-- The complete input cursor belongs to the selected row. -/
  live : Cursor entry body i j method bytes s
  /-- The following sequence uses this same row. -/
  slot : readLE s.mem hashFrame 8 = word (104 * i)
  /-- The script start and zero separator count remain live. -/
  regs : ScanRegs base s.regs

/-- Steps that change only volatile registers preserve the full scan. -/
theorem Reader.move (h : Reader base entry body i j method bytes s)
    (regs : InputRegs entry.regs i j t.regs) (held : ScanRegs base t.regs) (mem : t.mem = s.mem) :
    Reader base entry body i j method bytes t :=
  ⟨⟨regs, by rw [mem]; exact h.live.saved, by rw [mem]; exact h.live.slots,
    by rw [mem]; exact h.live.writes, by rw [mem]; exact h.live.stream⟩,
    mem ▸ h.slot, held⟩

/-- The linked parser changes its scratch and two local references,
preserving every part of the live signing state. -/
theorem Reader.read (h : Reader base entry body i j method bytes s)
    (held : ParserKept s.regs t.regs) (keep : scanArea.Preserved 112 s.mem t.mem) :
    Reader base entry body i j method bytes t := by
  obtain ⟨changes, slot, frame⟩ := scanChanges keep
  exact ⟨h.live.advance held changes (h.live.stream.after frame (away (by decide))),
    slot.trans h.slot, h.regs.kept held⟩

/-- The completed CompactSize call changes the stream prefix while
preserving the selected row, object and scan registers. -/
theorem Reader.count {result : List UInt8} {link : Word}
    (h : Reader base entry body i j method bytes s)
    (post : CompactPost s link result t) : Reader base entry body i j method result t :=
  ⟨h.live.advance post.kept post.changes.inputs post.stream,
    (post.changes _ _ (away (by decide)) (away (by decide))).trans h.slot,
    h.regs.kept post.kept⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
