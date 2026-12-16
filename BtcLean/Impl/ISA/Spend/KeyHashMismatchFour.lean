import BtcLean.Impl.ISA.Spend.KeyHashMismatchRV64
import BtcLean.Impl.ISA.Spend.KeyHashMismatchX86
import BtcLean.Impl.ISA.Spend.KeyHashRejections
import BtcLean.Impl.ISA.Spend.KeyHashFourObserved
import BtcLean.Impl.ISA.RV64.VerifyKeyHashMismatch
import BtcLean.Impl.ISA.X86.VerifyUnlockMismatch

/-!
  # Four public returns at EQUALVERIFY

  A mismatch bypasses all signature operations. The witnesses
  choose legal scratch values separately for each of the four
  callers and retain the error return from each reached test.

  Checked claims:
  * The two Go error interfaces and both verifier status words report the mismatch.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

set_option maxRecDepth 65536


/-- All four universal rejection paths have reached comparison
and cleanup paths ending at the indicated caller states. -/
def MismatchPaths (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (rv : Btcd.RiscV.State) (x : X86.State)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  let n := tx.body.inputs.val.length
  let bytes := input.scriptSig.code.val
  Rejections i n bytes hash signature key false ∧
    RVMismatchExit i n bytes hash signature key false rv ∧
    XMismatchExit i n bytes hash signature key false x ∧
    RV64.VerifySplitFixture.KeyHash.MismatchExit hash signature.data key.data rc ∧
    X86.Verify.SequencePool.KeyHash.MismatchExit hash signature.data key.data xc

/-- With a mismatching key hash the admitted primitive replies give
actual public returns. Both Go callers observe non-nil errors and
both Core callers observe zero and EQUALVERIFY. -/
theorem Rejections.witness
    (runs : Rejections i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
      false)
    (different : Hash160.hash160 key.data ≠ hash) :
    ∃ rv x rc xc, MismatchPaths tx i input hash signature key rv x rc xc ∧
      FourObserved hash key false rv x rc xc := by
  obtain ⟨rv, r, pcR, valueR⟩ := runs.1.witness
  obtain ⟨x, t, pcX, valueX⟩ := runs.2.1.witness
  obtain ⟨rc, cr, pr, restoredR, br, statusR⟩ := runs.2.2.1.witness
  obtain ⟨xc, cx, px, tls, restoredX, bx, statusX⟩ := runs.2.2.2.witness
  refine ⟨rv, x, rc, xc, ⟨runs, r, t, cr, cx⟩, ⟨pcR, pcX, pr, px⟩,
    ⟨restoredR, tls, restoredX⟩, ⟨valueR, valueX, ?_⟩, ⟨br, bx.trans br.symm⟩, ?_⟩
  · rw [br, bx]
    decide
  · dsimp only
    rw [ite_eq_right different]
    exact ⟨statusR, statusX⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
