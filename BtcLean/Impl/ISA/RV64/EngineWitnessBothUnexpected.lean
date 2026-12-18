import BtcLean.Impl.ISA.RV64.EngineWitnessBothScripts
import BtcLean.Impl.ISA.Spend.WitnessFlags

/-!
  # Unexpected witness rejection on RV64 with two scripts

  Both scripts can carry bytes. The constructor parses them,
  checks the two templates, then rejects the selected witness
  before the engine can run.

  Checked claims:
  * The checked caller returns a nil engine and the copied error.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State)
open Tokenizer (word)
open RV64.NewEngine Spend

set_option maxRecDepth 65536

variable {i count n : Nat} {sig pk : List UInt8} {m : Memory} {flags : Script.Flags}

/-- The caller passes the complete flag argument without changing
the selected input, locking slice or thread registers. -/
def registers (flags : Script.Flags) (i : Nat) (pk : List UInt8) (j : Nat) : Word :=
  if j = 15 then btcdFlagArgument flags else Split.regs i pk j

/-- Four allocations, the witness check and the conversion end with
the actual constructor return at the supplied final state. -/
def Rejected (m : Memory) (flags : Script.Flags) (i : Nat) (pk : List UInt8)
    (out : State) : Prop :=
  let r := registers flags i pk
  ∃ vm pair main alt s u before t,
    ViaStacks permissions live respond old vm pair main alt r m s ∧
    BuildWitness.ViaBox permissions respond old s u ∧ CheckedTrace permissions u before ∧
    (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep permissions before t ∧
    BuildWitness.Rejected live m old s t ∧
    Returns permissions t (fun v => v = out ∧ Unexpected live m old r v)

private theorem access (a : Word) (h : a.toNat % 8 = 0) (size : a.toNat + 8 ≤ 0x2000000) :
    DataAccess permissions.readable a 8 :=
  ⟨h, readable (size.trans (by decide))⟩

/-- With a complete script pair and a positive unexpected witness
count, the installed caller returns a nil engine and error 63.
The caller retains every consensus bit in the original argument. -/
theorem reject (caller : WitnessCaller m i count n sig pk SequenceWit.images)
    (valid : i < count) (fit : count ≤ 2 ^ 21) (fits : n < 2 ^ 63) (present : 0 < n)
    (first : Parses sig) (second : Parses pk) (sigOk : sig.length ≤ 10000)
    (pkOk : pk.length ≤ 10000) (nonempty : word pk.length ≠ 0)
    (plain : Script.isPayToScriptHash pk = false) (absent : Script.witnessProgram? pk = none)
    (on : flags.witness = true) (hash : flags.p2sh = true) :
    ∃ out, Rejected m flags i pk out ∧
      Unexpected live m old (registers flags i pk) out ∧ out.pc = 0x5000 := by
  obtain ⟨env, support, image, helpers⟩ := prepared caller.1
  have observed := caller.observed valid fit access fits
  have a := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn caller.1) first sigOk
  have b := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.lockingIn caller.1) second pkOk
  obtain ⟨clean, push, minimal, enabled, p2sh, _⟩ :=
    btcdFlagArgument_witness flags on hash
  have guard : readLE m (registers flags i pk 27 + 16) 8 = 0x7000 :=
    caller.1.readField (i := 6) rfl
  have ret := returns_unexpected (r := registers flags i pk) (sig := sig) (pk := pk)
    env (SplitFixture.entryIn valid fit caller.1 access) (.inr nonempty) clean push plain absent
    rfl a.access.guard (by rw [guard]; decide) objects apart stackClear image a b rfl sigOk pkOk
    support stackAllocations minimal enabled p2sh observed present helpers SequenceWit.box
    (show (0x5000 : Word) &&& ~~~1 = 0x5000 by decide)
  obtain ⟨vm, pair, main, alt, s, u, before, t, ready, call, path, jump, step, failed,
    prior, out, trace, last, done, result⟩ := ret
  exact ⟨out, ⟨vm, pair, main, alt, s, u, before, t, ready, call, path, jump, step, failed,
    prior, out, trace, last, done, rfl, result⟩, result, result.1⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
