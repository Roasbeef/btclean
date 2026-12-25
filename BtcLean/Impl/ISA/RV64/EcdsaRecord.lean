import BtcLean.Impl.ISA.SliceAt

/-!
  # The record of one ECDSA check in btcd

  The segwit verifier describes its check in a record of the type
  SignatureVerification. It holds the scheme, the public key, the signature
  and the digest.

  Checked claims:
  * The record stays valid while its bytes and those of its slices do.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The record at `c` asks for an ECDSA check. -/
structure EcdsaRecord (P : Word → Prop) (m : Memory) (c : Word) (key der hash : List UInt8) :
    Prop where
  /-- The record is aligned. -/
  aligned : c.toNat % 8 = 0
  /-- The record lies in permitted memory. -/
  span : Span P c 104
  /-- The scheme is ECDSA. -/
  kind : m c = 0
  /-- The public key. -/
  key : SliceAt P m (c + 8) key
  /-- The signature without its hash type. -/
  der : SliceAt P m (c + 32) der
  /-- The signature hash. -/
  hash : SliceAt P m (c + 80) hash
  /-- The capacities are valid Go capacities. -/
  caps : (readLE m (c + 24) 8).toNat < 2 ^ 63 ∧ (readLE m (c + 48) 8).toNat < 2 ^ 63 ∧
    (readLE m (c + 96) 8).toNat < 2 ^ 63

variable {P : Word → Prop} {m heap : Memory} {c : Word} {key der hash : List UInt8}

/-- The three lengths at their offsets in the record. -/
theorem EcdsaRecord.sizes (h : EcdsaRecord P m c key der hash) :
    readLE m (c + 16) 8 = word key.length ∧ readLE m (c + 40) 8 = word der.length ∧
      readLE m (c + 88) 8 = word hash.length := by
  have k := h.key.size
  have s := h.der.size
  have d := h.hash.size
  rw [BitVec.add_assoc] at k s d
  exact ⟨k, s, d⟩

/-- The record stays valid if its bytes and those of its slices do. -/
theorem EcdsaRecord.kept (h : EcdsaRecord P m c key der hash)
    (same : ∀ x, P x → heap x = m x) : EcdsaRecord P heap c key der hash where
  aligned := h.aligned
  span := h.span
  kind := by
    have first := h.span.2 0 (by decide)
    rw [BitVec.add_zero] at first
    exact (same c first).trans h.kind
  key := h.key.kept same (h.span.field 8 24 (by decide))
  der := h.der.kept same (h.span.field 32 24 (by decide))
  hash := h.hash.kept same (h.span.field 80 24 (by decide))
  caps := by
    have part (off : Nat) (fits : off + 8 ≤ 104) :
        readLE heap (c + word off) 8 = readLE m (c + word off) 8 :=
      read_kept same (h.span.field off 8 fits)
    exact ⟨(congrArg BitVec.toNat (part 24 (by decide))).trans_lt h.caps.1,
      (congrArg BitVec.toNat (part 48 (by decide))).trans_lt h.caps.2.1,
      (congrArg BitVec.toNat (part 96 (by decide))).trans_lt h.caps.2.2⟩

end BtcLean.Impl.ISA.RV64.WitnessVerify
