import BtcLean.Impl.ISA.RV64.VerifyLegacyLoader
import BtcLean.Impl.ISA.Core.SequenceWitness
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Flags
import BtcLean.Impl.ISA.RV64.VerifyUnlockFixture

/-!
  # The RV64 caller with consensus flags and a selected witness

  The linked caller reads the transaction through the checker
  and compares the first two witness cursors. No witness payload
  is needed for that comparison.

  Checked claims:
  * The witness header survives the entire fixed and variable loader.
  * Either cursor comparison gives the selected emptiness bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept bounded parts)
open EngineWitness (Segment)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {sig pk : List UInt8} {flags : Flags} {m : Memory} {empty : Bool}
  {r : Nat → Word} {s t u v : State} {tokens : List Script.Token}

/-- Only x13 changes between consensus flag words. -/
def registers (flags : Flags) (i : Nat) : Word :=
  if i = 13 then KeyHash.Bip66.argument flags else regs i

/-- The split loader sees the witness comparison and the
transaction in the same caller memory. -/
def initial (m : Memory) (empty : Bool) (sig pk : List UInt8) : Memory :=
  memoryWith (Core.SequenceWitness.install m empty) sig pk

private def clear (s : Segment) : Bool :=
  decide (s.start.toNat + s.size ≤ 2 ^ 64 ∧
    (s.start.toNat + s.size ≤ 0x4900 ∨ 0x4918 ≤ s.start.toNat))

/-- The three witness words are separate from every loader
segment, including the variable-length locking script. -/
theorem room (small : pk.length ≤ 10000) (part : Segment) (mem : part ∈ parts pk) :
    DisjointRead part.start part.size Core.SequenceWitness.address 24 := by
  have free : (parts pk).all clear = true := by
    rw [VerifySequenceFixture.parts, List.all_append, Bool.and_eq_true]
    refine ⟨?_, by decide +kernel⟩
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
    simp only [clear, Segment.image, List.size_toArray, List.length_map, decide_eq_true_eq]
    rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
    omega
  exact (Core.SequenceWitness.apart (of_decide_eq_true
    (List.all_eq_true.mp free part mem))).flip

/-- The caller's witness pointers compare equal exactly when the
selected input has no witness items, even after loading both scripts. -/
theorem cursors (m : Memory) (empty : Bool) (sig : List UInt8)
    (small : pk.length ≤ 10000) :
    let out := initial m empty sig pk
    (readLE out 0x4900 8 == readLE out (0x4900 + 8) 8) = empty ∧
    (readLE out (0x4900 + 8) 8 == readLE out 0x4900 8) = empty := by
  have same (j : Nat) (bound : j + 8 ≤ 24) :
      readLE (initial m empty sig pk) (0x4900 + word j) 8 =
        readLE (Core.SequenceWitness.install m empty) (0x4900 + word j) 8 := by
    have page : DisjointRead 0x2000 4096 0x4900 24 := away (by decide)
    exact (Core.SplitScript.frame _ _ _ _ (page.field j 8 bound)).trans
      (Segment.outsideReadWith (fun s hs => (room small s hs).field j 8 bound))
  have first : readLE (initial m empty sig pk) 0x4900 8 =
      readLE (Core.SequenceWitness.install m empty) 0x4900 8 := same 0 (by decide)
  have last : readLE (initial m empty sig pk) (0x4900 + 8) 8 =
      readLE (Core.SequenceWitness.install m empty) (0x4900 + 8) 8 := same 8 (by decide)
  dsimp only
  rw [first, last]
  exact Core.SequenceWitness.cursors m empty

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
