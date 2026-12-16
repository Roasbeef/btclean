import BtcLean.Impl.ISA.Spend.LegacyHashParsedSignature
import BtcLean.Impl.ISA.Spend.ScriptCrypto
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchPayloads

/-!
  # The signed input's three verification arguments

  We evaluate the pure ECDSA rule on the three slices at the checker
  boundary. The checker has yet to run at this point.

  Checked claims:
  * The script on the third input checks the generator key and the DER
    prefix against the missing-output SINGLE digest.
  * The same inputs in the x86-64 check record give that exact verdict.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script BtcLean.Secp256k1 BtcLean.Impl.Btcd.RiscV
open X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- The independent Script rule for the signed third input uses the
uncompressed generator key, DER prefix and exact digest one. -/
theorem signedSingle_ecdsa :
    Ecdsa.verifyEncoded false signedSingle.key.data signedSingle.signature.data.dropLast
      Sighash.one.bytes = scriptCheck .none signedCoins 2 signedSingle.tx := by
  have spent : signedCoins[2]? = some signedSingle.coin := rfl
  obtain ⟨_, last, single, missing⟩ := signedSingle_fields
  change Sighash.isSingle (0x83 : UInt8).toUInt32 = true at single
  rw [scriptCheck_keyHash rfl signedSingle.selected spent signedSingle.seq signedSingle.pk
    signedSingle.size, decide_eq_true signedSingle.same, Bool.true_and,
    keyHashSignature_code signedSingle.size last, Sighash.legacy_single_bug _ _ single missing]

/-- Evaluate the pure verification rule on the operands in the
record pointed to by the second checker argument. -/
def checkRecord (d : X86.State) : Bool :=
  let ptr := d.regs 3
  ScriptCrypto.verify d.mem (readLE d.mem (ptr + 8) 8) (readLE d.mem (ptr + 16) 8)
    (readLE d.mem (ptr + 32) 8) (readLE d.mem (ptr + 40) 8)
    (readLE d.mem (ptr + 80) 8) (readLE d.mem (ptr + 88) 8)

/-- The entered checker receives the three immutable inputs whose
mathematical verification agrees with Script and returns true. -/
def SignedRecord (d : X86.State) : Prop :=
  TxRead.slice d.mem (d.regs 3 + 8) = signedSingle.key.data ∧
  TxRead.slice d.mem (d.regs 3 + 32) = signedSingle.signature.data.dropLast ∧
  TxRead.slice d.mem (d.regs 3 + 80) = Sighash.one.bytes ∧
  checkRecord d = scriptCheck .none signedCoins 2 signedSingle.tx ∧ checkRecord d = true

/-- The three measured slices determine the same Boolean as the
independent Script check, without assuming a verification reply. -/
theorem signedSingle_record {g y d : X86.State} (call : DispatchCall y d)
    (returned : SingleReturned g y)
    (inputs : TxRead.slice d.mem (packetPtr + 8) = signedSingle.key.data ∧
      TxRead.slice d.mem (packetPtr + 32) = signedSingle.signature.data.dropLast) :
    SignedRecord d := by
  have bytes := call.digest returned
  have key := inputs.1
  have der := inputs.2
  have actual : checkRecord d = scriptCheck .none signedCoins 2 signedSingle.tx := by
    unfold checkRecord
    rw [call.packet]
    rw [TxRead.slice, show packetPtr + 8 + 8 = packetPtr + 16 by decide] at key
    rw [TxRead.slice, show packetPtr + 32 + 8 = packetPtr + 40 by decide] at der
    rw [TxRead.slice, show packetPtr + 80 + 8 = packetPtr + 88 by decide] at bytes
    exact (ScriptCrypto.verify_reads key der bytes).trans signedSingle_ecdsa
  unfold SignedRecord
  rw [call.packet]
  exact ⟨key, der, bytes, actual, actual.trans signedSingle_accepts⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
