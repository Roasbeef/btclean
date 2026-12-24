import BtcLean.Impl.ISA.SliceAt

/-!
  # The record of a Schnorr check in btcd

  btcd describes a signature check in a record of 104 bytes. The first byte
  selects the scheme. The slices of the public key, of the signature and of the
  signature hash follow. A fourth slice, the signature with its hash type, is
  only a key for the cache.

  Checked claims:
  * The record depends only on its own bytes and on the bytes of its slices.
  * The lengths of the three slices lie at fixed offsets.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The record at `c` asks for a Schnorr check. -/
structure SchnorrRecord (P : Word → Prop) (m : Memory) (c : Word) (key sig hash : List UInt8) :
    Prop where
  /-- The record is aligned. -/
  aligned : c.toNat % 8 = 0
  /-- The record lies in permitted memory. -/
  span : Span P c 104
  /-- The scheme is BIP340. -/
  kind : m c = 1
  /-- The public key. -/
  key : SliceAt P m (c + 8) key
  /-- The signature without its hash type. -/
  sig : SliceAt P m (c + 32) sig
  /-- The signature hash. -/
  hash : SliceAt P m (c + 80) hash

/-- The three lengths at their offsets in the record. -/
theorem SchnorrRecord.sizes {P : Word → Prop} {m : Memory} {c : Word} {key sig hash : List UInt8}
    (h : SchnorrRecord P m c key sig hash) :
    readLE m (c + 16) 8 = word key.length ∧ readLE m (c + 40) 8 = word sig.length ∧
      readLE m (c + 88) 8 = word hash.length := by
  have k := h.key.size
  have s := h.sig.size
  have d := h.hash.size
  rw [BitVec.add_assoc] at k s d
  exact ⟨k, s, d⟩

/-- The record stays valid if its bytes and those of its slices do. -/
theorem SchnorrRecord.kept {P : Word → Prop} {m heap : Memory} {c : Word}
    {key sig hash : List UInt8} (h : SchnorrRecord P m c key sig hash)
    (same : ∀ x, P x → heap x = m x) : SchnorrRecord P heap c key sig hash where
  aligned := h.aligned
  span := h.span
  kind := by
    have first := h.span.2 0 (by decide)
    rw [BitVec.add_zero] at first
    exact (same c first).trans h.kind
  key := h.key.kept same (h.span.field 8 24 (by decide))
  sig := h.sig.kept same (h.span.field 32 24 (by decide))
  hash := h.hash.kept same (h.span.field 80 24 (by decide))

end BtcLean.Impl.ISA.Taproot
