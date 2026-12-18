import SailVerifyKeyHashWriterService

/-!
  # Correspondence for regular signing segments

  Checked claims:
  * Checked instructions pair with Sail between the original
    service responses, preserving their exact interleaving.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool}

/-- Ordinary signing consists of checked client segments and
the original write, finalize and clear responses. -/
abbrev Path := Relation.ReflTransGen fun s t =>
  CheckedTrace permissions s t ∨ Service s t

/-- Each intervening client segment agrees with Sail and all
service edges are taken on the same two states. -/
abbrev Paired := Relation.ReflTransGen fun s t => PairedIn permissions Images s t ∨ Service s t

/-- A trace of client instructions introduces no service edges. -/
theorem segment (trace : CheckedTrace permissions s t) : Path s t :=
  .single (.inl trace)

private theorem within :
    permissions.Within (withinImages permissions Images) := by
  refine ⟨fun x ex => ?_, fun _ h => h, fun _ h => h⟩
  obtain ⟨a, code, part, lo, hi⟩ := ex.2.2
  exact ⟨a, code, part, ex, lo, hi⟩

/-- The loaded text remains intact, and alignment of the last
PC suffices to pair every preceding client segment. -/
theorem Path.paired (images : Loaded permissions Images s.mem) (path : Path s t) :
    Loaded permissions Images t.mem ∧ (t.pc.toNat % 2 = 0 → Paired s t) := by
  induction path with
  | refl => exact ⟨images, fun _ => .refl⟩
  | tail _ next ih =>
    rcases next with trace | edge
    · have bounded := CheckedTrace.mono trace within
      refine ⟨ih.1.after bounded, fun even =>
        (ih.2 (CoreSequence.aligned (checked trace) even)).trans ?_⟩
      exact Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _
        (paired_segment_closed VerifySequencePool.ordinary CoreSequence.gap ih.1 bounded even)
    exact ⟨edge.images ih.1, fun _ => (ih.2 edge.even).tail (.inr edge)⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.segment
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.Path.paired

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
