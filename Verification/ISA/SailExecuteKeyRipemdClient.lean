import SailExecuteKeyRipemdThrough

/-!
  # Reusing the paired digest in the checked caller

  Preserve every service choice while projecting to the existing
  checked Step milestone. A continuation may use the returned
  caller, stack and transaction without choosing the earlier replies.

  Checked claims:
  * The paired service chain gives the original checked client
    through the same publication and return states.
  * The paired result retains every admitted reply when extended.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory HashThroughIn AfterPublication)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P Q : State → State → Prop}

/-- Dropping the paired evidence gives the original checked
publication path with the same service choices, returned Step
state and continuation. -/
theorem ThroughDigest.client (run : ThroughDigest tx coins i input coin h signature key P) :
    let sig := input.scriptSig.code.val
    let m := verifierMemory tx.body i input sig h
    HashThroughIn m i sig h signature key fun c =>
      ∃ z, AfterPublication m i sig h signature key c z ∧ P c z := by
  obtain ⟨u, ⟨_, _, _, checked, request, _⟩, possible, through⟩ := run
  refine ⟨u, checked, request, ?_⟩
  intro first
  obtain ⟨back, yes, reply⟩ := possible first
  obtain ⟨t, w, write, submits⟩ := through back reply
  refine ⟨back, t, w, yes, write.2.2.1, ?_⟩
  intro second
  obtain ⟨v, s, ⟨response, done, _, ready, _⟩, sums⟩ := submits second
  refine ⟨v, s, response, done, ready, ?_⟩
  intro third
  obtain ⟨out, c, z, result, returned, next⟩ := sums third
  obtain ⟨a, b, left, _, right, _, placed⟩ := returned.wrappers
  obtain ⟨_, _, _, _, _, _, resumed⟩ := returned.caller
  exact ⟨out, a, b, c, result, returned.sum, left, right, placed.place, placed.stack,
    z, resumed.client, next⟩

/-- Every continuation on the actual resumed Step state applies to
the paired path without changing any prior response. -/
theorem ThroughDigest.extend (run : ThroughDigest tx coins i input coin h signature key P)
    (step : ∀ q c z, Resumed tx coins i input coin h signature key q c z → P c z → Q c z) :
    ThroughDigest tx coins i input coin h signature key Q := by
  obtain ⟨u, sha, possible, through⟩ := run
  refine ⟨u, sha, possible, fun back reply => ?_⟩
  obtain ⟨t, w, write, submits⟩ := through back reply
  refine ⟨t, w, write, fun second => ?_⟩
  obtain ⟨v, s, ready, sums⟩ := submits second
  refine ⟨v, s, ready, fun third => ?_⟩
  obtain ⟨out, c, z, reply, result, next⟩ := sums third
  obtain ⟨q, _, _, _, _, _, resumed⟩ := result.caller
  exact ⟨out, c, z, reply, result, step q c z resumed next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughDigest.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughDigest.extend

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
