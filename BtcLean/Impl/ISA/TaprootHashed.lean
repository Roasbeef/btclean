import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.Spend.BodySpan
import BtcLean.Script.Sighash.Taproot

/-!
  # The cached hashes for the BIP341 signature hash

  btcd computes five hashes once for each transaction. They commit to the
  inputs, to the outputs and to the outputs that the transaction spends. They
  follow the 96 bytes for BIP143 in one object.

  Checked claims:
  * The hashes stay valid while the bytes of the object stay the same.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Script.Sighash.Taproot

/-- The object at `at_` holds the hashes of a transaction that spends `outs`. -/
structure Hashed (P : Word → Prop) (m : Memory) (at_ : Word) (body : TxBody) (outs : List TxOut) :
    Prop where
  /-- There is an object. -/
  some : at_ ≠ 0
  /-- Its five hashes lie in permitted memory. -/
  span : Span P (at_ + 96) 160
  /-- The hash of the previous outputs. -/
  prevouts : ShaReply.argument m (at_ + 96) 32 = shaPrevouts (inputCommitments body)
  /-- The hash of the sequence numbers. -/
  sequences : ShaReply.argument m (at_ + 128) 32 = shaSequences (inputCommitments body)
  /-- The hash of the outputs. -/
  outputs : ShaReply.argument m (at_ + 160) 32 = shaOutputs body.outputs.val
  /-- The hash of the spent scripts. -/
  scripts : ShaReply.argument m (at_ + 192) 32 = shaScriptPubKeys outs
  /-- The hash of the spent amounts. -/
  amounts : ShaReply.argument m (at_ + 224) 32 = shaAmounts outs

/-- The hashes stay valid while their bytes do. -/
theorem Hashed.kept {P Q : Word → Prop} {m heap : Memory} {at_ : Word} {body : TxBody}
    {outs : List TxOut} (h : Hashed P m at_ body outs) (same : ∀ x, P x → Q x ∧ heap x = m x) :
    Hashed Q heap at_ body outs := by
  have part (off : Nat) (fits : off + 32 ≤ 160) :
      ShaReply.argument heap (at_ + 96 + BitVec.ofNat 64 off) 32 =
        ShaReply.argument m (at_ + 96 + BitVec.ofNat 64 off) 32 := by
    unfold ShaReply.argument
    congr 1
    funext i
    exact congrArg UInt8.ofBitVec (same _ ((h.span.field off 32 fits).2 i i.isLt)).2
  have p0 := part 0 (by decide)
  have p1 := part 32 (by decide)
  have p2 := part 64 (by decide)
  have p3 := part 96 (by decide)
  have p4 := part 128 (by decide)
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at p0 p1 p2 p3 p4
  exact ⟨h.some, h.span.mono fun x mem => (same x mem).1, p0.trans h.prevouts,
    p1.trans h.sequences, p2.trans h.outputs, p3.trans h.scripts, p4.trans h.amounts⟩

end BtcLean.Impl.ISA.Taproot
