import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The caller's prepared transaction hashes

  Core computes the three BIP143 hashes over a transaction before the
  first signature check and passes them in an object. Its ready byte
  tells SignatureHash to copy them.

  Checked claims:
  * The object survives every write in the stack block.
-/

namespace BtcLean.Impl.ISA.Core.Bip143

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize

variable {ok : Word → Prop} {z : Word × Nat} {sp : Word} {m heap : Memory}
  {os : List (Word × Nat)}

open ShaReply (argument)

variable {cache : Word} {body : TxBody}

/-- A prepared PrecomputedTransactionData object. Its ready byte is at
offset 257 and the three hashes are at 161, 193 and 225. -/
structure Cached (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory)
    (cache : Word) (body : TxBody) :
    Prop where
  /-- The pointer is not null. -/
  some : cache ≠ 0
  /-- The hashes and the ready byte are a caller range. -/
  area : Foreign ok z sp (cache + 161#64) 97
  /-- The BIP143 hashes are ready. -/
  ready : readLE m (cache + 257#64) 1 = 1
  /-- The first hash covers every outpoint. -/
  prevouts : argument m (cache + 161#64) 32#64 =
    Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst))
  /-- The second hash covers every sequence number. -/
  sequences : argument m (cache + 193#64) 32#64 =
    Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd))
  /-- The third hash covers every output. -/
  outputs : argument m (cache + 225#64) 32#64 = Sha256.sha256d (encodeElems body.outputs.val)

/-- A part of the cached area at an offset from the object. -/
theorem Cached.part (h : Cached ok z sp m cache body) (o k : Nat) (low : 161 ≤ o)
    (fits : o + k ≤ 258) : Foreign ok z sp (cache + BitVec.ofNat 64 o) k := by
  have := h.area.field (o - 161) k (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le low] at this

/-- The cache survives writes in the block. -/
theorem Cached.after {os : List (Word × Nat)} (h : Cached ok z sp m cache body)
    (keep : Changes (spots sp os) m heap) (fit : Within z os) : Cached ok z sp heap cache body := by
  have at_ (o : Nat) (low : 161 ≤ o) (fits : o + 32 ≤ 258) :
      argument heap (cache + BitVec.ofNat 64 o) 32#64 =
        argument m (cache + BitVec.ofNat 64 o) 32#64 :=
    keep.argument ((h.part o 32 low fits).2.clear fit)
  exact ⟨h.some, h.area,
    ((h.part 257 1 (by decide) (by decide)).keep keep fit).trans h.ready,
    (at_ 161 (by decide) (by decide)).trans h.prevouts,
    (at_ 193 (by decide) (by decide)).trans h.sequences,
    (at_ 225 (by decide) (by decide)).trans h.outputs⟩

end BtcLean.Impl.ISA.Core.Bip143
