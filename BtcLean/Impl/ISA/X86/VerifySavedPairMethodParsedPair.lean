import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKeyRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockDerTrace

/-!
  # The linked DER return under the original flags

  Use the entry reached by the SEC1 reply. Pass the actual
  signature and both returned objects through the two compact
  calls on the existing pair of unpadded 32-byte fields.

  Checked claims:
  * Each eligible DER trace returns to the verifier with both original objects.
  * Both compact calls have replies and every permitted reply continues.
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
  {flags : Script.Flags} {origin target u t d r y k : State}
  {tx : Tx} {i : Nat} {coin : Coin}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {left right : List UInt8}

/-- After a matching key reply, both linked compact calls on two
unpadded, in-range 32-byte fields lead to a successful DER return.
The same verifier recovers the objects from the actual replies. -/
theorem MethodDigest.parsePair
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (request : MethodKeyRequest flags tx i hash signature key method origin y k)
    (size : hash.length = 20) (parsed : Spend.keyParses key = true)
    (pair : Pair32 signature.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (rep : Faithful encode sig) :
    PairChecked encode sig signature key left right y k := by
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
  obtain ⟨c, filled⟩ := init.fill entry h.memory.source size pair first second cleared
  obtain ⟨s, called⟩ := filled.call entry h.memory.source size
  refine ⟨init.request.initial rep cleared, s, called, called.request.reply sig, ?_⟩
  intro response compact
  obtain ⟨out, ok⟩ := called.success entry h.memory.source size pair lo hi compact
  refine ⟨out, ok, ?_⟩
  rw [ok.publicKey]
  rw [belowKey entry.beforeKey le_rfl] at object
  exact object

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
