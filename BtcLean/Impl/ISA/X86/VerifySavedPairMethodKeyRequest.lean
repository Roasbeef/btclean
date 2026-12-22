import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKeyReply

/-!
  # The actual SEC1 request after the flagged digest path

  Keep the independent digest at the pointer used by the
  verifier and expose the service input as a byte list.
  Quantify the response over arbitrary object encodings.

  Checked claims:
  * The key pointer and length name the original second push.
  * The request admits a reply and every reply satisfies the linked continuation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y : State}
  {tx : Tx} {i : Nat} {coin : Coin}

/-- The verifier requests a parse of the selected key. Every reply
keeps its relation to the caller and to the exact signing digest. -/
structure MethodKeyRequest (flags : Script.Flags) (tx : Tx) (i : Nat)
    (hash signature key : List UInt8) (method : UInt8) (origin y k : State) : Prop where
  /-- The linked verifier called the SEC1 service. -/
  call : AtPublicParser key y k
  /-- The pointer and length name exactly the second pushed value. -/
  keyBytes : ShaReply.argument k.mem (k.regs 2) (k.regs 1) = key
  /-- The saved comparison and backup still belong to this caller. -/
  caller : CheckCaller flags signature key origin k.mem
  /-- The checker still holds the caller's verification flags. -/
  saved : readLE k.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags
  /-- The live digest pointer still addresses the returned signing digest. -/
  digest : ShaReply.argument k.mem (k.regs 5) 32 =
    (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes
  /-- Each object encoding admits a reply. All replies select the linked branch. -/
  replies : ∀ encode : Point → Vector UInt8 64, (∃ b, PublicReply encode k b) ∧
    ∀ b, PublicReply encode k b →
      MethodKeyReply flags tx i hash signature key method encode origin y k b

/-- The selected digest leads to the verifier's SEC1 call on the
copied key. All replies carry the same caller and signing digest. -/
theorem MethodDigest.keyRequest
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (good : Spend.HasKeyShape key) :
    ∃ k, MethodKeyRequest flags tx i hash signature key method origin y k := by
  obtain ⟨k, call⟩ := h.publicParser size good
  obtain ⟨caller, saved, digest⟩ := h.retained call.frame
  refine ⟨k, call, ?_, caller, saved, ?_, ?_⟩
  · have := call.bound
    exact ShaReply.reads call.request.2.2.2.2 (by omega) call.request.1.source.2
  · rw [call.live.2.1]
    exact digest
  intro encode
  exact ⟨call.request.reply encode, fun _ reply => h.keyReply size bound good call reply⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
