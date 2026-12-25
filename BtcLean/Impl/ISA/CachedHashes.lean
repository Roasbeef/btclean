import BtcLean.Impl.ISA.SegwitModes
import BtcLean.Impl.ISA.SliceAt

/-!
  # The BIP143 hashes that btcd caches for a transaction

  The caller of the script engine computes the hashes of the previous
  outputs, the sequence numbers and the outputs once for each transaction.

  Checked claims:
  * The object stays valid while its bytes do.
  * The serializer finds the hashes that it needs in the object.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash BtcLean.Serialize

/-- The object at `at_` holds the three hashes of the transaction. -/
structure CachedHashes (P : Word → Prop) (m : Memory) (at_ : Word) (body : TxBody) : Prop where
  /-- The object lies in permitted memory. -/
  span : Span P at_ 96
  /-- The hash of the previous outputs. -/
  prevouts : ShaReply.argument m at_ 32 =
    Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst))
  /-- The hash of the sequence numbers. -/
  sequences : ShaReply.argument m (at_ + 32) 32 =
    Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd))
  /-- The hash of the outputs. -/
  outputs : ShaReply.argument m (at_ + 64) 32 = Sha256.sha256d (encodeElems body.outputs.val)

variable {P Q : Word → Prop} {m heap : Memory} {at_ : Word} {body : TxBody}

/-- The hashes in a later memory, perhaps with more permissions. -/
theorem CachedHashes.now (h : CachedHashes P m at_ body) (sub : ∀ x, P x → Q x)
    (same : ∀ x, P x → heap x = m x) : CachedHashes Q heap at_ body := by
  have keep (off : Nat) (fits : off + 32 ≤ 96) :
      ShaReply.argument heap (at_ + word off) 32 = ShaReply.argument m (at_ + word off) 32 := by
    unfold ShaReply.argument
    congr 1
    funext j
    exact congrArg UInt8.ofBitVec (same _ ((h.span.field off 32 fits).2 j j.isLt))
  have first := keep 0 (by decide)
  rw [show at_ + word 0 = at_ from BitVec.add_zero _] at first
  exact ⟨h.span.mono sub, first.trans h.prevouts, (keep 32 (by decide)).trans h.sequences,
    (keep 64 (by decide)).trans h.outputs⟩

/-- The serializer finds its hashes. -/
theorem CachedHashes.hashed {v : Segwit.Args} (h : CachedHashes P m v.hashes body)
    (tx : TxRead.body m v.tx = body) : Segwit.Hashed m v := by
  unfold Segwit.Hashed
  rw [tx]
  exact ⟨h.prevouts, h.sequences, h.outputs⟩

end BtcLean.Impl.ISA
