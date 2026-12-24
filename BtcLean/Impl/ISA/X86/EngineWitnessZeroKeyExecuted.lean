import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyChecked

/-!
  # The x86-64 Execute return after an empty public-key push

  A single reached HASH160 result determines the equality branch. If
  the comparison succeeds, the checked signature path uses that same
  constructor, engine, stack and service memory.

  Checked claims:
  * All commitments and bounded signatures lead to the original public
    Execute return with the corresponding error and false verdict.
  * Every permitted choice of service scratch preserves the result.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer TokenizerImages
open RV64.EngineWitness (Segment old live window)
open X86.NewEngine X86.Execute
open KeyHash

set_option autoImplicit false
set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature : Script.Token} {op : UInt8}
  {m left right scratch allocation assignment : Memory}
  {s z a out : State} {flags : Script.Flags}

/-- The public ABI observation and its full checked path through either
the comparison failure or CHECKSIG belong to the same engine. -/
structure ZeroKeyExecuted (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig hash : List UInt8) (signature : Script.Token) (op : UInt8) (s : State)
    (first second third left right scratch allocation assignment : Memory)
    (out : State) (ok : Bool) : Prop extends ZeroKeyObserved m flags hash signature out ok where
  /-- The selected constructor supplied this activation and locking script. -/
  start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s
  /-- Both original pushes parse to the selected signature and empty key. -/
  pushes : ZeroKeyPush sig signature op
  /-- The commitment has exactly twenty bytes. -/
  size : hash.length = 20
  /-- The returned digest and the selected continuation share the same reached state. -/
  path : ∃ u z, ReturnedZeroKeyHash m sig hash signature op s u first second third z ∧
    if Hash160.hash160 [] = hash then
      ∃ a, ReachedCheckSig m sig hash signature ⟨op, []⟩ s z left right a ∧
        ZeroKeyChecked m flags i sig hash signature op a scratch allocation assignment out
    else Mismatch m sig hash signature ⟨op, []⟩ s z left right out

/-- For every choice of scratch memory the measured x86-64 engine
returns the selected script error and a false public verdict. -/
theorem Constructed.executeZeroKey
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (seq : ZeroKeyPush sig signature op)
    (images : Segment.Installed m
      (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash) verifierSegments))
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20)
    (first second third left right scratch allocation assignment : Memory) :
    ∃ out, ZeroKeyExecuted m flags i sig hash signature op s first second third left right
      scratch allocation assignment out false := by
  obtain ⟨_, duplicate⟩ := built.duplicateZeroKey ok seq size
  obtain ⟨_, dispatch⟩ := duplicate.dispatchZeroKey built ok seq size
  obtain ⟨_, _, entered⟩ := dispatch.digestZeroKey ok seq
  obtain ⟨u, reached⟩ := entered.shaZeroKey ok seq
  obtain ⟨z, path⟩ := reached.finishHashZeroKey ok seq first second third
  obtain ⟨_, _, _, _, _, test⟩ := path.compareZeroKey built ok seq size
  by_cases same : Hash160.hash160 [] = hash
  · obtain ⟨a, check⟩ := test.checkSigZeroKey path built ok seq size same left right
    obtain ⟨out, checked, returned⟩ := check.checkedZeroKey built seq images ok size same
      scratch allocation assignment
    refine ⟨out, returned, built, seq, size, u, z, path, ?_⟩
    rw [ite_eq_left same]
    exact ⟨a, check, checked⟩
  obtain ⟨out, rejected⟩ := test.rejectZeroKey ok seq same left right
  refine ⟨out, rejected.observedZeroKey same flags, built, seq, size, u, z, path, ?_⟩
  rw [ite_eq_right same]
  exact rejected

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
