import BtcLean.Impl.ISA.X86.VerifyUnlockSecpReply

/-!
  # The x86-64 ECDSA result at the linked verifier return site

  The three services can use different mathematical witnesses for
  their objects. Faithfulness of the byte representations makes the
  result agree with the checker-local ECDSA test.

  Checked claims:
  * The returned EAX equals the test of the same key, DER body and digest.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out z a c d : State} {code : Nat} {output : List UInt8}


variable {tx : Tx} {i : Nat} {coin : Coin} {ptr address array : Word}
  {method : UInt8} {v first entry choice : State}

open Core.Legacy.Readback (resultTest readLocalKey readItem)

/-- Each allowed verification integer agrees with the test of the
original key, shortened signature and linked hash return buffer. -/
theorem VerifyRequest.verdict (call : VerifyRequest y t s) (rep : Faithful encode sig)
    (route : LegacyHashReturn tx i coin hash signature key ptr address array method
      v first entry choice y epilogue)
    (shape : Spend.HasKeyShape key) (pair : Pair32 signature.dropLast left right)
    (pub : KeyResult encode key 1 (ShaReply.argument b.mem verifySP 64))
    (h : ParsedDer sig left right y b e u out) (after : Normalized sig y b out t)
    (reply : VerifyReply encode sig s z) :
    (z.regs 0).truncate 32 = if returnedTest y then 1 else 0 := by
  obtain ⟨point, r, v, code, verified, abi⟩ := reply
  obtain ⟨keyObj, normal, digest⟩ := call.inputs after
  rw [keyObj, normal, digest] at verified
  obtain ⟨_, _, _, norm, _⟩ := after.signature
  have result := rep.composed pair pub h.compact norm verified
  have fit : signature.dropLast.length < 2 ^ 64 := by
    rw [pair.2.2]
    simp [pair.1, pair.2.1]
  rw [abi.result, result, returnedTest, resultTest, readLocalKey shape route.keyBytes,
    readItem route.shorter fit]
  split <;> rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
