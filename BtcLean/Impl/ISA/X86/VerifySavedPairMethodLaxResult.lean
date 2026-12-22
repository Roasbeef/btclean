import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerify
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxResult

/-!
  # The selected signature test after a lax parse

  The actual normalization and verification requests use the digit
  pair returned by the linked parser, including the reset branch.

  Checked claims:
  * Each verification response returns the independent signature test in AL.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.Legacy (image)
open Eval.PubKey
open Core.Legacy.Readback (resultTest readLocalKey readItem)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y a s b e q out z k : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8} {padL padR : Nat}

/-- Every admitted signature verification reply agrees with the
readback of the original checker, including its actual digest. -/
theorem MethodDigest.laxVerdict
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (call : VerifyRequest y a s) (rep : Faithful encode sig)
    (limit : signature.length ≤ 520) (shape : Spend.HasKeyShape key)
    (pair : LaxFields signature.dropLast left right padL padR)
    (pub : KeyResult encode key 1 (ShaReply.argument b.mem verifySP 64))
    (der : ParsedDer sig (compactField (keptDigits left right))
      (compactField (keptDigits right left)) y b e q out)
    (after : Normalized sig y b out a)
    (reply : VerifyReply encode sig s z) :
    (z.regs 0).truncate 32 = if returnedTest y then 1 else 0 := by
  obtain ⟨point, scalar, value, code, verified, abi⟩ := reply
  obtain ⟨keyObj, normal, digest⟩ := call.inputs after
  rw [keyObj, normal, digest] at verified
  obtain ⟨_, _, _, norm, _⟩ := after.signature
  have result := rep.composedLax pair pub der.compact norm verified
  have fit : signature.dropLast.length < 2 ^ 64 := by
    rw [List.length_dropLast]
    omega
  rw [abi.result, result, returnedTest, resultTest, readLocalKey shape h.keyBytes,
    readItem h.shorter fit]
  split <;> rfl

/-- Each matched DER return reaches the actual normalization and
verification services. Both have replies. Every reply returns to
the original checker with its independently computed result in AL. -/
theorem MethodDigest.afterLaxFields
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (rep : Faithful encode sig) (size : hash.length = 20)
    (limit : signature.length ≤ 520) (shape : Spend.HasKeyShape key)
    (pair : LaxFields signature.dropLast left right padL padR) :
    AfterPair encode sig key (compactField (keptDigits left right))
      (compactField (keptDigits right left)) y (returnedTest y) := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  intro b e q out der pub
  rw [der.publicKey] at pub
  obtain ⟨s, call⟩ := der.normalize h.memory.source size
  refine ⟨s, call, call.reply der pair.compactPair, ?_⟩
  intro a reply
  have norm := call.resume der reply
  obtain ⟨c, verify⟩ := h.verify norm size
  refine ⟨norm, c, verify, verify.reply norm pub, ?_⟩
  intro z response
  exact (verify.resume response).verified h.memory.source size
    (h.laxVerdict verify rep limit shape pair pub der norm response)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
