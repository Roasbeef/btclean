import BtcLean.Impl.ISA.RV64.EngineCandidateMemory
import BtcLean.Impl.ISA.X86.EngineCandidateMemory

/-!
  # One constructor memory for both P2SH decisions

  The extended image list includes the push-only routine even when
  NewEngine skips that call. Loading the ordinary parser over this
  memory leaves the scripts, witness length and every other byte intact.

  Checked claims:
  * Reinstalling the selected witness length is the identity.
  * On either target the extended caller is fixed by the parser loader.
-/

namespace BtcLean.Impl.ISA.Spend.WitnessCaller

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open RV64.EngineWitness (Segment)
open Tokenizer (word)

variable {i count : Nat} {sig pk : List UInt8}

set_option maxRecDepth 65536

/-- Loading the witness length a second time over the selected entry
leaves every byte unchanged, including all the linked images. -/
theorem reloadWitness {images : List Segment} (raw : Memory) (valid : i < count)
    (fit : count ≤ 2 ^ 21) (small : sig.length ≤ 10000) (size : pk.length ≤ 10000)
    (code : Segment.ordered 0xf000 (images ++ [.field 0x1000000 0x4000]) = true) (n : Nat) :
    let field := [Segment.field 0x4048 (word n)]
    let m := Segment.loadWith (Segment.loadWith raw field)
      (SplitFixture.parts i count sig pk images)
    Segment.loadWith m field = m := by
  intro field m
  funext x
  by_cases hit : (x - 0x4048).toNat < 8
  · have hole : TxFixture.Gap i x.toNat := by
      rw [BitVec.toNat_sub] at hit
      change (2 ^ 64 - 0x4048 + x.toNat) % 2 ^ 64 < 8 at hit
      unfold TxFixture.Gap
      omega
    have keep : m x = Segment.loadWith raw field x :=
      TxFixture.gap valid fit small size code hole
    rw [keep]
    have present : field.any (fun p => decide ((x - p.start).toNat < p.size)) = true := by
      change (decide ((x - 0x4048).toNat < 8) || false) = true
      rw [Bool.or_false, decide_eq_true hit]
    simp only [Segment.loadWith, present, ite_true]
  have away : ∀ part ∈ field, part.size ≤ (x - part.start).toNat := by
    intro part mem
    have eq : part = Segment.field 0x4048 (word n) := List.mem_singleton.mp mem
    subst part
    exact Nat.le_of_not_gt hit
  exact Segment.outsideWith away

/-- The RV64 parser loader preserves the caller including the push-only
code, for arbitrary bytes outside the selected fields. -/
theorem reloadRV64 (raw : Memory) (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (size : pk.length ≤ 10000) (n : Nat) :
    let m := RV64.EngineWitness.Candidate.memory raw i count n sig pk
    RV64.EngineWitness.Malformed.memory m i count n sig pk = m := by
  intro m
  have src := RV64.EngineWitness.Candidate.installed raw valid fit small size n
  have base := RV64.EngineWitness.Candidate.original valid fit small size src
  have same : Segment.loadWith m [.field 0x4048 (word n)] = m :=
    reloadWitness raw valid fit small size RV64.EngineWitness.Candidate.ordered n
  unfold RV64.EngineWitness.Malformed.memory
  rw [same]
  exact base.1.same

/-- The x86-64 parser loader preserves the caller including the push-only
code, for arbitrary bytes outside the selected fields. -/
theorem reloadX86 (raw : Memory) (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (size : pk.length ≤ 10000) (n : Nat) :
    let m := X86.EngineWitness.Candidate.memory raw i count n sig pk
    X86.EngineWitness.Malformed.memory m i count n sig pk = m := by
  intro m
  have src := X86.EngineWitness.Candidate.installed raw valid fit small size n
  have base := X86.EngineWitness.Candidate.original valid fit small size src
  have same : Segment.loadWith m [.field 0x4048 (word n)] = m :=
    reloadWitness raw valid fit small size X86.EngineWitness.Candidate.ordered n
  unfold X86.EngineWitness.Malformed.memory
  rw [same]
  exact base.1.same

end BtcLean.Impl.ISA.Spend.WitnessCaller
