import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySingleReach
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyDecisionExample

/-!
  # Returning the singleton's actual digest on x86-64

  With only a method byte, the local signature is empty. The hash
  function still executes its missing-output SINGLE path and returns
  thirty-two bytes. The functional verifier rejects the empty signature.

  Checked claims:
  * The linked hash returns from the third input with the full 0x83 method.
  * RAX addresses the special digest, R13 addresses the empty vector and
    the functional test and independent Script check both reject.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample

open BtcLean.Impl.ISA.EvalImages
open Spend.LegacyHashExample (singleton singleton_fields)
open Core.Legacy.Readback (item readItem resultTest)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

private theorem rejects (pub digest : List UInt8) :
    Ecdsa.verifyEncoded false pub [] digest = false := by
  unfold Ecdsa.verifyEncoded
  split
  · cases parseSec1 pub <;> rfl
  rfl

/-- The selected singleton reaches the actual hash return with the
special digest at RAX. The shortened vector is empty and both the
functional test and the independent Script verdict reject it. -/
theorem singleton_return :
    ∃ array ptr address v u t d y,
      LegacyHashReturn singleton.tx 2 singleton.coin singleton.hash singleton.signature.data
        singleton.key.data ptr address array 0x83 v u t d y ∧
      t.pc = coreAMD64SignatureHashBase ∧ Returns permissions t (· = y) ∧
      y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
      ShaReply.argument y.mem (y.regs 0) 32 = 1 :: List.replicate 31 0 ∧
      item y.mem (y.regs 13) = [] ∧ returnedTest y = false ∧
      Script.scriptCheck .none (List.replicate 3 singleton.coin) 2 singleton.tx = false := by
  let _ := Core.Legacy.caller singleton.tx 2 singleton.coin
  have last : singleton.signature.data.getLast? = some 0x83 := by rw [singleton_fields.1]; rfl
  obtain ⟨array, ptr, address, _, v, u, t, d, y, h⟩ :=
    (reachLegacySingle singleton.limits singleton.selected singleton.seq singleton.pk
      singleton.size singleton.same singleton.good last singleton_fields.2.2.2.1
      singleton_fields.2.2.2.2).witness
  have empty : item y.mem (y.regs 13) = [] := readItem h.shorter (by decide)
  have reject : returnedTest y = false := by rw [returnedTest, resultTest, empty, rejects]
  refine ⟨array, ptr, address, v, u, t, d, y, h, h.returns.1, h.returns.2, h.checker.1,
    ?_, empty, reject, ?_⟩
  · have single : Script.Sighash.isSingle (0x83 : UInt8).toUInt32 := singleton_fields.2.2.2.1
    rw [h.digest, Script.Sighash.legacy_single_bug _ _ single singleton_fields.2.2.2.2,
      Script.Sighash.one_bytes]
  exact (h.agrees (by decide) singleton.selected (by rfl) singleton.seq singleton.pk
    singleton.size singleton.same singleton.good).symm.trans reject

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample
