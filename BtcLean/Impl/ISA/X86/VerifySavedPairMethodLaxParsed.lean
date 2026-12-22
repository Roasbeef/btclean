import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKeyRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxTrace

/-!
  # The original verifier parses the measured lax fields

  Use the lengths and padding recovered from the original signature.
  The compact parser can keep the digits or clear the pair.

  Checked claims:
  * Every parsed key and initializer response reaches the measured compact plan.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.Legacy (image)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y a s b e q out z k : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8} {padL padR : Nat}

/-- The selected request enters the linked lax parser. Each key
and initializer response reaches a compact call or reset on the measured fields. -/
theorem MethodDigest.parseLaxFields
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (request : MethodKeyRequest flags tx i hash signature key method origin y k)
    (size : hash.length = 20) (parsed : Spend.keyParses key = true)
    (limit : signature.length ≤ 520)
    (pair : LaxFields signature.dropLast left right padL padR)
    (rep : Faithful encode sig) :
    LaxChecked encode sig signature key left right y k := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨existsReply, replies⟩ := request.replies encode
  refine ⟨request.call, existsReply, ?_⟩
  intro b pub
  have next := (replies b pub).next
  rw [ite_eq_left parsed] at next
  obtain ⟨e, entry, object, _, _, _⟩ := next
  obtain ⟨w, init⟩ := entry.compact h.memory.source size
  refine ⟨e, w, entry, init, init.request.reply, ?_⟩
  intro q cleared
  obtain ⟨t, choice⟩ := init.laxChoice entry h.memory.source size limit pair cleared
  rw [belowKey entry.beforeKey le_rfl] at object
  exact ⟨init.request.initial rep cleared, object, t, choice,
    choice.invoke entry h.memory.source size pair sig⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
