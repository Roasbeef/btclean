import BtcLean.Impl.ISA.RV64.EngineWitnessBothUnexpected
import BtcLean.Impl.ISA.RV64.EngineWitnessAbsent
import BtcLean.Impl.ISA.Spend.ConstructorFlags

/-!
  # The RV64 constructor returns with the supplied consensus flags

  If WITNESS is off, NewEngine never needs the selected witness.
  Otherwise P2SH must be on and the helper must see an empty witness.
  The locking script matches neither template. Both checked paths
  return the initialized engine with the same four allocations.

  Checked claims:
  * Two complete scripts with a nonempty locking script reach the
    checked nil-error return on both admissible branches.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State)
open Tokenizer (word)
open RV64.NewEngine Spend

set_option maxRecDepth 65536

variable {i count n : Nat} {sig pk : List UInt8} {m : Memory} {flags : Script.Flags}

/-- The original checked constructor path ends with the engine, script
pair and two stacks at the four addresses supplied by the responder. -/
def Constructed (m : Memory) (flags : Script.Flags) (i : Nat) (sig pk : List UInt8)
    (out : State) : Prop :=
  Returned permissions live respond old (window 0) (window 1) (window 2) (window 3)
    (registers flags i pk) m 0xc000 (word sig.length) (word sig.length) out

private theorem access (a : Word) (h : a.toNat % 8 = 0) (size : a.toNat + 8 ≤ 0x2000000) :
    DataAccess permissions.readable a 8 :=
  ⟨h, readable (size.trans (by decide))⟩

/-- The linked RV64 constructor succeeds for complete scripts outside
both templates when WITNESS is off, or when it is on with P2SH and
the selected witness is empty. All other consensus bits are free. -/
theorem construct (caller : WitnessCaller m i count n sig pk SequenceWit.images)
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (first : Parses sig) (second : Parses pk) (sigOk : sig.length ≤ 10000)
    (pkOk : pk.length ≤ 10000) (nonempty : word pk.length ≠ 0)
    (plain : Script.isPayToScriptHash pk = false) (absent : Script.witnessProgram? pk = none)
    (allowed : flags.witness = true → flags.p2sh = true ∧ n = 0) :
    ∃ out, Constructed m flags i sig pk out := by
  obtain ⟨env, support, image, helpers⟩ := prepared caller.1
  let r := registers flags i pk
  let e := SplitFixture.entryIn valid fit caller.1 access
  have a := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn caller.1) first sigOk
  have b := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn caller.1) second pkOk
  have guard : readLE m (r 27 + 16) 8 = 0x7000 := caller.1.readField (i := 6) rfl
  have room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat := by rw [guard]; decide
  have even : r 1 &&& ~~~1 = r 1 := (by decide : (0x5000 : Word) &&& ~~~1 = 0x5000)
  have path : ∃ vm pair main alt out, Returned permissions live respond old vm pair main alt
      r m 0xc000 (word sig.length) (word sig.length) out := by
    cases on : flags.witness with
    | false =>
      obtain ⟨clean, push, minimal, off, _⟩ := btcdFlagArgument_withoutWitness flags on
      exact returns_unlessHash (r := r) (sig := sig) (pk := pk) env e (.inr nonempty)
        clean push (.inr plain) rfl a.access.guard room objects apart stackClear image a b rfl
        sigOk pkOk support stackAllocations minimal off transaction even
    | true =>
      obtain ⟨hash, rfl⟩ := allowed on
      obtain ⟨clean, push, minimal, enabled, p2sh, _⟩ := btcdFlagArgument_witness flags on hash
      have observed := caller.observed valid fit access (by decide)
      exact returns_witnessAbsent (r := r) (sig := sig) (pk := pk) env e (.inr nonempty)
        clean push plain absent rfl a.access.guard room objects apart stackClear image a b rfl
        sigOk pkOk support stackAllocations minimal enabled p2sh observed
        ⟨helpers.build, helpers.test⟩ transaction even
  obtain ⟨vm, pair, main, alt, out, ret⟩ := path
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨out, ret⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
