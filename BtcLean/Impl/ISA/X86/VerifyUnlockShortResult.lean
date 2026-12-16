import BtcLean.Impl.ISA.X86.VerifyUnlockSecpTrace
import BtcLean.Impl.ISA.Core.SecpShortReadback

/-!
  # The original short-form signature determines the verifier result

  The compact payloads are used only to interpret the signature
  object. The independent test reads the original short-form bytes
  and the same digest as the reached verifier.

  Checked claims:
  * Each admitted normalization and verification reply gives that
    test at the checked verifier return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.Legacy.Readback (resultTest readLocalKey readItem)

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {i x z : Nat} {deep : Bool}
  {y k b e w q s t u out : State} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {coin : Coin} {ptr address array : Word} {method : UInt8}
  {v first entry choice : State} {epilogue : Option State}
  {response : State}

/-- Each allowed verification integer agrees with the test of the
original key, shortened signature and linked hash return buffer. -/
theorem VerifyRequest.shortVerdict (call : VerifyRequest y t s) (rep : Faithful encode sig)
    (route : LegacyHashReturn tx i coin hash signature key ptr address array method
      v first entry choice y epilogue)
    (shape : Spend.HasKeyShape key) (pair : ShortPair signature.dropLast left right x z)
    (pub : KeyResult encode key 1 (ShaReply.argument b.mem verifySP 64))
    (h : ParsedDer sig (compactField left) (compactField right) y b e u out)
    (after : Normalized sig y b out t)
    (reply : VerifyReply encode sig s response) :
    (response.regs 0).truncate 32 = if returnedTest y then 1 else 0 := by
  obtain ⟨point, r, v, code, verified, abi⟩ := reply
  obtain ⟨keyObj, normal, digest⟩ := call.inputs after
  rw [keyObj, normal, digest] at verified
  obtain ⟨_, _, _, norm, _⟩ := after.signature
  have result := rep.composedShort pair pub h.compact norm verified
  have fit : signature.dropLast.length < 2 ^ 64 := by
    rw [pair.length]
    have fit := pair.fit
    omega
  rw [abi.result, result, returnedTest, resultTest, readLocalKey shape route.keyBytes,
    readItem route.shorter fit]
  split <;> rfl


/-- Every successful parser history reaches the two services and
returns the independently computed test of the original local operands. -/
theorem LegacyHashReturn.afterShort
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v first entry choice y epilogue)
    (rep : Faithful encode sig) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (pair : ShortPair signature.dropLast left right x z) :
    AfterPair encode sig key (compactField left) (compactField right) y (returnedTest y) := by
  let _ := Core.Legacy.caller tx i coin
  intro b e u out parsed pub
  rw [parsed.publicKey] at pub
  obtain ⟨s, call⟩ := parsed.normalize h.memory.source size
  refine ⟨s, call, call.reply parsed pair.compactPair, ?_⟩
  intro t reply
  have norm := call.resume parsed reply
  obtain ⟨c, verify⟩ := norm.verify h size
  exact ⟨norm, c, verify, verify.reply norm pub,
    fun _ response => (verify.resume response).verified h.memory.source size
      (verify.shortVerdict rep h shape pair pub parsed norm response)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
