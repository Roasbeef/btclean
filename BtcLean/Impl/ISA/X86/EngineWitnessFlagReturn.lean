import BtcLean.Impl.ISA.X86.EngineWitnessBothUnexpected
import BtcLean.Impl.ISA.X86.EngineWitnessAbsent
import BtcLean.Impl.ISA.Spend.ConstructorFlags

/-!
  # The x86-64 constructor returns with the supplied consensus flags

  If WITNESS is off, NewEngine never needs the selected witness.
  Otherwise P2SH must be on and the helper must see an empty witness.
  The locking script matches neither template. Both checked paths
  return the initialized engine with the same four allocations.

  Checked claims:
  * Two complete scripts with a nonempty locking script reach the
    checked nil-error return on both admissible branches.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open RV64.EngineWitness (Segment old live window)
open Tokenizer (word)
open X86.NewEngine Spend

set_option maxRecDepth 65536

variable {i count n : Nat} {sig pk : List UInt8} {m : Memory} {flags : Script.Flags}

/-- The original checked constructor path ends with the engine, script
pair and two stacks at the four addresses supplied by the responder. -/
def Constructed (m : Memory) (flags : Script.Flags) (i : Nat) (sig pk : List UInt8)
    (out : State) : Prop :=
  Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
    (registers flags i pk) .unknown m 0xc000 (word sig.length) (word sig.length) out

private theorem access (a : Word) (_h : a.toNat % 8 = 0) (size : a.toNat + 8 ≤ 0x2000000) :
    UserSpan permissions.readable a 8 :=
  readable (size.trans (by decide))

/-- The linked x86-64 constructor succeeds for complete scripts outside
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
  have guard : readLE m (r 14 + 16) 8 = 0x7000 := caller.1.readField (i := 6) rfl
  have link : readLE m (r 4) 8 = 0x5000 := caller.1.readField (i := 7) rfl
  have canonical : (readLE m (r 4) 8).toNat < 2 ^ 47 := by rw [link]; decide
  have path : ∃ vm pair main alt out, Returned permissions live respond old 0 vm pair main alt
      r .unknown m 0xc000 (word sig.length) (word sig.length) out := by
    cases on : flags.witness with
    | false =>
      obtain ⟨_, _, _, _, clean, push, minimal, off⟩ := btcdFlagArgument_withoutWitness flags on
      exact returns_unlessHash (r := r) (sig := sig) (pk := pk) (f := .unknown) (fs := 0)
        env e (.inr nonempty) clean push (.inr plain) rfl rfl rfl a.access.guard
        (by rw [guard]; decide) objects
        Split.clearAt Push.free image a b rfl sigOk pkOk support stackAllocations
        minimal off transaction canonical
    | true =>
      obtain ⟨hash, rfl⟩ := allowed on
      obtain ⟨_, _, _, _, _, clean, push, minimal, enabled, p2sh⟩ :=
        btcdFlagArgument_witness flags on hash
      have observed := caller.observed valid fit access (by decide)
      exact returns_witnessAbsent (r := r) (sig := sig) (pk := pk) (f := .unknown) (fs := 0)
        env e observed (.inr nonempty) clean push minimal enabled p2sh plain absent rfl rfl rfl
        canonical objects Split.clearAt Push.free image a b rfl sigOk pkOk support
        stackAllocations helpers.build helpers.test transaction
  obtain ⟨vm, pair, main, alt, out, ret⟩ := path
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  exact ⟨out, ret⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
