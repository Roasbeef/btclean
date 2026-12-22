import BtcLean.Impl.ISA.RV64.VerifyBackupResultView
import BtcLean.Impl.ISA.RV64.VerifyBackupUnwind

/-!
  # The RV64 saved stack after the final Script decision

  Core copies both argument slots when P2SH is active. The status
  store leaves that copy intact. The destructor skips the copy only
  when its three pointers are null.

  Checked claims:
  * The saved stack bounds determine all three cursor loads.
  * Releasing the optional copy preserves the verdict and main stack.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

open Core.SequencePool (headers payload reader)
open KeyHash (trueStack falseStack AtResult ImageAt OperandsReleased TrueDepth)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)

open Core.StackItems (withRegion withItems Owned restrictFresh)
open VerifySequenceFixture (live imageIndex kept releases)
open VerifySequencePool (respond)
variable {code verdict : Word}

/-- The first saved element is at the backup address when P2SH is active. -/
def savedStart (flags : Flags) : Word := if flags.p2sh then backup else 0

/-- The two-element saved vector has no spare capacity. -/
def savedEnd (flags : Flags) : Word := if flags.p2sh then backup + 48 else 0

/-- The caller sees the exact vector bounds selected by the P2SH flag. -/
theorem SavedPair.bounds (copy : SavedPair flags m left right) :
    readLE m (sp + 80) 8 = savedStart flags ∧
    readLE m (sp + 88) 8 = savedEnd flags ∧
    readLE m (sp + 96) 8 = savedEnd flags := by
  unfold SavedPair at copy
  unfold savedStart savedEnd
  split at copy
  · rename_i enabled
    simp only [enabled, ite_true]
    obtain ⟨first, last, cap⟩ := copy.header
    rw [BitVec.add_assoc] at last cap
    exact ⟨first, last, cap⟩
  rename_i disabled
  rw [ite_eq_right disabled, ite_eq_right disabled]
  exact copy

/-- The verifier has loaded both bounds and computed the byte count. -/
def AtRelease (flags : Flags) (verdict : Word) (s : State) : Prop :=
  s.pc = coreRV64VerifyScriptBase + 380 ∧
    Cursors (registers flags) sp 0x6028 verdict (savedStart flags) (savedEnd flags)
      (savedEnd flags - savedStart flags) s.regs

/-- The trace contains both saved payload releases and the array release
when the caller made a saved copy. Otherwise it stays at the same PC. -/
def DropSaved (flags : Flags) (left right : List UInt8) (s t : State) : Prop :=
  if flags.p2sh then SavedDeleted left right s t else t = s

/-- Entering the active stack destructor preserves the verdict and memory. -/
theorem AtRelease.drop (entry : AtRelease flags verdict s)
    (copy : SavedPair flags s.mem left right)
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem) :
    ∃ t, DropSaved flags left right s t ∧ MainEntry coreRV64VerifyScriptBase t ∧
      Leaving (registers flags) sp 0x6028 verdict t.regs ∧ t.mem = s.mem := by
  obtain ⟨pc, cur⟩ := entry
  unfold SavedPair at copy
  unfold savedStart savedEnd at cur
  unfold DropSaved
  split at copy
  · rename_i enabled
    rw [ite_eq_left enabled, ite_eq_left enabled] at cur
    obtain ⟨t, release, target, leave, same⟩ := copy.release env pc cur
    exact ⟨t, by rw [ite_eq_left enabled]; exact release, .inr target, leave, same⟩
  rename_i disabled
  rw [ite_eq_right disabled, ite_eq_right disabled] at cur
  exact ⟨s, by rw [ite_eq_right disabled], .inl ⟨pc, cur.2.1, cur.2.2.1⟩, cur.1, rfl⟩

/-- The output word is writable, live and separate from the verifier,
the stack guard and the four-element array. -/
theorem resultSlot (flags : Flags) :
    StatusSlot permissions live sp 0x6028 (headers 4) (registers flags 15) := by
  change StatusSlot permissions live sp 0x6028 (headers 4) 0x4000
  intro _
  exact ⟨⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩,
    kept (by decide), away (by decide), away (by decide), away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
