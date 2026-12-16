import BtcLean.Impl.ISA.Core.LegacyBody
import BtcLean.Impl.ISA.SerializerAmount

/-!
  # Core output fields at the signing writer

  The amount travels by value. The locking script remains in its
  original external allocation, including for an empty script.

  Checked claims:
  * An eight-byte copy gives exactly the amount on the wire.
  * Every active output object is distinct from its script buffer.
  * Its external length and payload match the selected locking script.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Serialize
open Tokenizer (word)
open private position offsetLe from BtcLean.Impl.ISA.Core.LegacyScripts

variable {m heap : Memory} {p ptr src : Word} {x : TxOut} {body : TxBody} {j : Nat}

/-- The amount received through a local eight-byte copy has its
exact little-endian wire encoding, including its high bit. -/
theorem OutputAt.amount_copy (h : OutputAt m p ptr x)
    (copy : readLE heap src 8 = readLE m p 8) :
    ShaReply.argument heap src 8 = Codec.encode x.value :=
  SerializerWord.read64 (copy.trans h.1)

/-- The full measured slice is exactly the original locking script. -/
theorem outputPayload (h : ScriptRange m ptr (ptr + word x.scriptPubKey.code.val.length)
    x.scriptPubKey.code.val) :
    ShaReply.argument m ptr (word x.scriptPubKey.code.val.length) = x.scriptPubKey.code.val :=
  ShaReply.reads rfl (by have := h.bound; omega) h.contents

/-- The active output begins at its 40-byte stride without wrap. -/
theorem outputAddress (bound : j < 2 ^ 17) :
    (entry 0x2900000 40 j).toNat = 0x2900000 + 40 * j := by
  rw [entry, BitVec.toNat_add, word, BitVec.toNat_ofNat,
    show (0x2900000 : Word).toNat = 0x2900000 from rfl]
  omega

/-- The external script pointer is above all output rows, and
the full script lies inside the five MiB locking pool. -/
theorem outputBounds (limits : Spend.TxLimits body) (active : j < body.outputs.val.length) :
    let ptr := dataAt 0x3000000 (locking body) j
    let x := body.outputs.val[j]
    0x3000000 ≤ ptr.toNat ∧ ptr.toNat + x.scriptPubKey.code.val.length ≤ 0x3500000 ∧
      entry 0x2900000 40 j + 8 ≠ ptr := by
  intro ptr x
  have idx : j < (locking body).length := by simpa [locking] using active
  have space := (lockingFits limits).2
  have room : (0x3000000 : Word).toNat + (buffers (locking body)).flatten.length ≤ 2 ^ 64 := by
    change 0x3000000 + _ ≤ _
    omega
  have point : ptr.toNat = 0x3000000 + ((buffers (locking body)).take j).flatten.length :=
    position idx room
  have endAt := offsetLe idx
  rw [show (locking body)[j] = x.scriptPubKey.code.val by simp [x, locking]] at endAt
  have size := (reserve_spec x.scriptPubKey.code.val.length).1
  refine ⟨by omega, by omega, ?_⟩
  intro same
  have bound := lt_of_lt_of_le active limits.outputs
  have low := congrArg BitVec.toNat same
  rw [BitVec.toNat_add, outputAddress bound, show (8 : Word).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)] at low
  omega

/-- Separation from the object forces external storage. The size
field has the external bias of 29 and the first word is the pointer. -/
theorem OutputAt.storage (h : OutputAt m p ptr x) (outside : p + 8 ≠ ptr) :
    readLE m (p + 8 + 28) 4 = word (x.scriptPubKey.code.val.length + 29) ∧
    readLE m (p + 8) 8 = ptr := by
  rcases h.2.1 with short | ext
  · exact (outside short.2.2).elim
  exact ext

end BtcLean.Impl.ISA.Core.Legacy
