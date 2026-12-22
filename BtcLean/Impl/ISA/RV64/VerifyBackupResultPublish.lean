import BtcLean.Impl.ISA.RV64.VerifyBackupResultRoute
import BtcLean.Impl.ISA.RV64.VerifyBackupPreserved

/-!
  # Publishing the RV64 verdict with a saved pair

  Checked claims:
  * The helper writes and status update preserve any saved copy.
  * The verifier publishes the decision and computes the correct allocation size.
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

/-- The helper frames, caller slots and final status word are all
separate from the saved stack. -/
theorem SavedPair.routed (h : SavedPair flags m left right)
    (small : left.length ≤ 520) (bound : right.length ≤ 520)
    (frame : Routed sp (templateLow sp) m heap) :
    SavedPair flags heap left right := by
  apply h.withHeader small bound
  · intro i fit
    rw [BitVec.add_assoc]
    have loc : ((80 : Word) + word i).toNat = 80 + i := by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      change (80 + i % 2 ^ 64) % 2 ^ 64 = 80 + i
      rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    exact frame.1 _ (by rw [loc]; omega) (by rw [loc]; omega)
  have a : DisjointRead sp 128 backup 3072 := away (by decide)
  have b : DisjointRead (templateLow sp) 120 backup 3072 := away (by decide)
  exact fun i k hi => frame.2.2.1 _ _ (a.field i k hi) (b.field i k hi)

/-- Writing the status preserves both saved payloads and all three pointers. -/
theorem SavedPair.reported (h : SavedPair flags m left right)
    (small : left.length ≤ 520) (bound : right.length ≤ 520) (code : Word) :
    SavedPair flags (report m (registers flags 15) code) left right := by
  have a : DisjointRead 0x4000 4 (sp + 80) 24 := away (by decide)
  have b : DisjointRead 0x4000 4 backup 3072 := away (by decide)
  exact h.after small bound (fun i k hi => (a.field i k hi).read_store ..)
    (fun i k hi => (b.field i k hi).read_store ..)

/-- Both possible verdicts store their public error code, check the
empty program object and load the original saved vector bounds. -/
theorem SavedPair.publish (copy : SavedPair flags s.mem left right)
    (text : TemplateText permissions s.mem (templateLow sp) coreRV64VerifyScriptBase verdictCode)
    (decision : Decision coreRV64VerifyScriptBase sp 0x6028 (registers flags) s.mem ok s)
    (null : readLE s.mem (sp + 104) 8 = 0) :
    CheckedArrives permissions s (fun t =>
      AtRelease flags (if ok then 1 else 0) t ∧
      t.mem = report s.mem (registers flags 15) (finalCode ok)) := by
  have access : Span permissions.readable sp 720 := readable (by decide)
  have aligned : sp.toNat % 8 = 0 := by decide
  have status := fun nz => (resultSlot flags nz).1
  have separate := fun nz => (resultSlot flags nz).2.2.1
  have choose : CheckedArrives permissions s (fun t =>
      t.pc = coreRV64VerifyScriptBase + 934 ∧
      t.mem = report s.mem (registers flags 15) (finalCode ok) ∧
      Cursors (registers flags) sp 0x6028 (if ok then 1 else 0)
        (savedStart flags) (savedEnd flags) (savedEnd flags) t.regs) := by
    obtain ⟨pc, _, args⟩ := decision
    obtain ⟨addr, rs, heap⟩ := s
    dsimp only at pc
    subst addr
    cases ok
    · exact unexpectedWithCopy text.1 access aligned args copy.bounds status text.2.1
    · exact acceptWithCopy text.1 access aligned args copy.bounds status text.2.1
  obtain ⟨⟨addr, rs, heap⟩, path, dest, same, cur⟩ := choose
  dsimp only at dest same cur
  subst addr heap
  have image := path.mapped text.1 text.2.1.2
  have zero := (keeps_report (lo := 0) s.mem (finalCode ok) separate
    104 (by decide) (by decide)).trans null
  obtain ⟨t, skip, pc, mem, ready⟩ := noProgramWithCopy image access aligned cur zero text.2.1
  exact ⟨t, path.trans skip, ⟨pc, ready⟩, mem⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
