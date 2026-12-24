import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyCompare
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyChecked

/-!
  # The complete RV64 Execute return for an empty key

  The comparison, signature length and encoding tests select the
  first error. All services use independent scratch choices and the
  return carries the original engine's argument and caller frame.

  Checked claims:
  * An empty second push reaches the public Execute return with a
    false verdict and the selected Go error on every branch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer TokenizerImages
open RV64.NewEngine RV64.Execute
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
      ∃ a, ReachedCheckSig m flags i sig hash signature ⟨op, []⟩ s z left right a ∧
        ZeroKeyChecked m flags i sig hash signature op a scratch allocation assignment out
    else Mismatch m flags i sig hash signature ⟨op, []⟩ s z left right out

/-- For every choice of scratch memory the measured RV64 engine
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
  obtain ⟨u, z, _, _, _, _, _, path, test⟩ :=
    built.compareZeroKey ok seq size first second third
  by_cases same : Hash160.hash160 [] = hash
  · obtain ⟨a, check⟩ := test.checkSig ok size same left right
    obtain ⟨out, checked, returned⟩ := check.checkedZeroKey built seq images ok size same
      scratch allocation assignment
    refine ⟨out, returned, built, seq, size, u, z, path, ?_⟩
    rw [ite_eq_left same]
    exact ⟨a, check, checked⟩
  obtain ⟨out, rejected⟩ := test.reject ok same left right
  refine ⟨out, rejected.observedZeroKey same, built, seq, size, u, z, path, ?_⟩
  rw [ite_eq_right same]
  exact rejected

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
