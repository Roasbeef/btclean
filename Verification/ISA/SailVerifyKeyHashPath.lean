import SailVerifyKeyHashService

/-!
  # Pairing RV64 signature checks across resolved calls

  Checked claims:
  * Each client segment through an aligned continuation retires
    in Sail. The interleaved service edges keep the same response.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable {s t : State}

/-- A signature path alternates the existing checked client with
explicit resolved responses reached while handling CHECKSIG. -/
abbrev SigPath := Relation.ReflTransGen fun s t => Across s t ∨ Service s t

/-- Pair all client instructions and retain each intervening
resolved response on exactly the same states. -/
abbrev PairedSig := Relation.ReflTransGen fun s t => PairedPath s t ∨ Service s t

/-- The original client, including its scoped service replies,
is a segment of the signature path. -/
theorem SigPath.across (run : Across s t) : SigPath s t :=
  .single (.inl run)

/-- A checked client trace needs no service replies. -/
theorem SigPath.checked (run : CheckedTrace permissions s t) : SigPath s t :=
  SigPath.across (CoreSequence.checked run)

/-- The return executes the checked instructions up to and
including the instruction restoring the saved PC. -/
theorem SigPath.returned (run : Returns permissions s (· = t)) : SigPath s t := by
  obtain ⟨_, _, path, _, last, rfl⟩ := run
  exact SigPath.checked (path.tail last)

/-- At every boundary the same code bytes remain available.
Aligning the final PC suffices to pair all preceding segments. -/
theorem SigPath.paired (images : Loaded permissions Images s.mem) (run : SigPath s t) :
    Loaded permissions Images t.mem ∧ (t.pc.toNat % 2 = 0 → PairedSig s t) := by
  induction run with
  | refl => exact ⟨images, fun _ => .refl⟩
  | tail _ next ih =>
    rcases next with run | edge
    · obtain ⟨after, path⟩ := CoreSequence.paired ih.1 run
      exact ⟨after, fun even =>
        (ih.2 (CoreSequence.aligned run even)).tail (.inl (path even))⟩
    exact ⟨edge.loaded ih.1, fun _ => (ih.2 edge.even).tail (.inr edge)⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.SigPath.across
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.SigPath.checked
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.SigPath.returned
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.SigPath.paired

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
