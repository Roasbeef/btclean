import SailExecuteKeyBooleanPop

/-!
  # The paired equality decision

  Both retained stack items and the verification code follow the
  same memory changes as the paired Boolean pop.

  Checked claims:
  * The actual PopBool result reaches the covered decision on
    the saved verifier frame.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions separate low)
open PushFixture (ram)
open NewEngine (Setup)
open EngineWitness.KeyHash (EqualCall EqualCode Compared CheckCall TestedEqual VerifyFields)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {s v w : State}

/-- The measured store, call, pop and decision have the same
endpoints as the ordinary client proof. -/
structure BooleanRecord (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (v s out u : State) : Prop where
  /-- The paired equality handler stores the result and returns. -/
  stored : BooleanPath s out
  /-- The paired wrapper consumes that stored result. -/
  popped : ∃ t, BooleanCall out t ∧ CheckCall out t ∧
    PairedReturnIn ram BooleanImages t (· = u)
  /-- Both original items and the verification fields remain live. -/
  test : TestedEqual m sig h signature key v s out u

/-- The paired client consumes the result of its own comparison
and preserves both original unlocking items. -/
theorem booleanDecision (seen : Compared h key v s)
    (call : EqualCall m i sig h signature key w v) (code : EqualCode v.mem)
    (setup : Setup permissions live old m)
    (fields : VerifyFields m) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ out u, BooleanRecord m sig h signature key v s out u := by
  obtain ⟨out, before, done⟩ := placeBoolean seen call code setup
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, entry⟩, _⟩ := call
  have lower := (done.kept _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans guard
  have image := code.after done.kept
  obtain ⟨u, afterPop, bit⟩ := popBoolean done image lower
  have kept := entry.2.2.kept.trans (done.kept.trans bit.kept)
  exact ⟨out, u, before, afterPop, done, bit, kept, image.after bit.kept, fields.after kept,
    bit.header done.main, done.first.keep bit.slots (by decide) kept,
    done.second.keep bit.slots (by decide) kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.booleanDecision

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
