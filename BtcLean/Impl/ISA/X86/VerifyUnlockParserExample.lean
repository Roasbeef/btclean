import BtcLean.Impl.ISA.X86.VerifyUnlockParserFailure
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySingleExample

/-!
  # The x86-64 singleton returns a failed key verification

  The concrete 33-byte key has a recognized tag but no SEC1 point.
  The checked caller therefore returns zero without trying the DER
  routine. The key parser itself remains a bounded crypto contract.

  Checked claims:
  * The independent SEC1 parser rejects this key.
  * Every point representation admits a finite linked caller path to
    checker +432 with zero in RAX and the independent Script rejection.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample

open BtcLean.Impl.ISA.EvalImages
open Spend.LegacyHashExample (singleton)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

/-- The singleton's compressed key is the wrong SEC1 point encoding
despite its recognized tag and correct length. -/
theorem singleton_key : Spend.keyParses singleton.key.data = false := by
  decide +kernel

/-- The same selected singleton reaches the hash return and then
the checked verifier return, with zero in RAX and a false Script verdict. -/
theorem singleton_failed (encode : Point → Vector UInt8 64) :
    ∃ array ptr address v u t d y k b z,
      LegacyHashReturn singleton.tx 2 singleton.coin singleton.hash singleton.signature.data
        singleton.key.data ptr address array 0x83 v u t d y ∧
      AtPublicParser singleton.key.data y k ∧ PublicReply encode k b ∧
      Returns permissions b (· = z) ∧ VerifyFailed y z ∧
      z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 0 = 0 ∧
      Script.scriptCheck .none (List.replicate 3 singleton.coin) 2 singleton.tx = false := by
  let _ := Core.Legacy.caller singleton.tx 2 singleton.coin
  obtain ⟨array, ptr, address, v, u, t, d, y, route, _, _, _, _, _, _, verdict⟩ :=
    singleton_return
  obtain ⟨k, path⟩ := route.publicParser singleton.size singleton.good
  obtain ⟨b, reply⟩ := path.request.reply encode
  obtain ⟨before, z, ran, dec, step, failed⟩ :=
    path.failed route.memory.source singleton.size reply singleton_key
  exact ⟨array, ptr, address, v, u, t, d, y, k, b, z, route, path, reply,
    ⟨before, z, ran, dec, step, rfl⟩, failed, failed.site.1, failed.result, verdict⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample
