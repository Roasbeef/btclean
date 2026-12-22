import BtcLean.Impl.ISA.RV64.EngineWitnessFlagTag
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDriverReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSecondCall
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSignerReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSecondBytes
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSignerUpper

/-!
  # The ordinary RV64 digest at the verifier return

  Both hash services answer the operands produced at their measured
  call sites. The driver and signer each return to their own caller.

  Checked claims:
  * Every pair of replies yields the specified digest slice.
  * The verifier recovers its own protected caller state.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

variable {x : State}

/-- Both hash replies, the driver return and the second checked
return yield the specified digest at the original verifier call. -/
def DigestThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u x v : State) (next : State → Prop) : Prop :=
  let code := keyHashCode hash signature.data
  let prior := Sighash.legacyPreimage code tx.body i method.toUInt32
  ∃ s, RV64.CheckedTrace permissions v s ∧ WireSumRequest x.mem prior s ∧ s.mem = v.mem ∧
    ∀ first, ∃ t k, WireSumGrant x.mem first prior s t ∧
      RV64.CheckedTrace permissions t k ∧ SecondCall x.mem prior k ∧ k.mem = t.mem ∧
      ∀ second, ∃ h z c, SecondGrant x.mem second prior k h ∧ DriverHeld x.mem h.mem ∧
        DriverReturned x.mem h z ∧ SignerReturned x.mem z c ∧
        VerifierDigest u c (Sighash.legacy code tx i method.toUInt32).bytes ∧ next c

/-- Every pair of digest replies restores the selected verifier
frame and returns the digest of the original signing preimage. -/
theorem readDigest
    (ready : MessageReady x.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
      tx.body i method.toUInt32) v)
    (upper : SigningUpper u.mem x.mem) (kept : Core.Heap.Preserved live old 296 u.mem x.mem)
    (valid : i < tx.body.inputs.val.length)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → Prop}
    (go : ∀ {c}, VerifierDigest u c (Sighash.legacy (keyHashCode hash signature.data)
      tx i method.toUInt32).bytes → next c) :
    DigestThrough tx i hash signature method u x v next := by
  obtain ⟨s, steps, req, mem⟩ := ready.sum
  refine ⟨s, steps, req, mem, ?_⟩
  intro first
  obtain ⟨t, grant⟩ := req.grant first
  obtain ⟨k, run, call, same⟩ := grant.send
  refine ⟨t, k, grant, run, call, same, ?_⟩
  intro second
  obtain ⟨h, answer⟩ := call.grant second
  obtain ⟨z, done⟩ := answer.returned
  obtain ⟨c, ret⟩ := done.signer
  have digest := ret.verifier kept upper (ret.data.trans (done.data.trans
    (answer.digest (tx := tx) valid regular)))
  exact ⟨h, z, c, answer, answer.held, done, ret, digest, go digest⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
