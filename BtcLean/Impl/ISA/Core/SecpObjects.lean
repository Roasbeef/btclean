import BtcLean.Impl.ISA.Core.SecpVerify

/-!
  # Unambiguous secp256k1 objects

  The ABI leaves the 64-byte representations opaque. Within each
  kind of object, equal bytes must describe equal operands. This
  prevents a caller from changing scalar or point witnesses while
  retaining the same machine-readable inputs. A pair of big-endian
  32-byte fields witnesses consistency of these requirements.

  Checked claims:
  * One concrete representation satisfies all the object requirements.
  * The same normalization request cannot have two different replies.
  * The same verification request cannot have two different codes.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- In-range scalar pairs and curve points have unique representations
within their respective object types. The zero pair has the representation
used by the compact initializer. -/
def Faithful (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64) : Prop :=
  (sig 0 0).toList = zero ∧
  (∀ p q : Point, p.OnCurve → q.OnCurve → (encode p).toList = (encode q).toList → p = q) ∧
  (∀ a b x y, a < groupOrder → b < groupOrder → x < groupOrder → y < groupOrder →
    (sig a b).toList = (sig x y).toList → a = x ∧ b = y)

/-- Two 32-byte big-endian fields give a possible object layout. -/
def pairBytes (x y : Nat) : Vector UInt8 64 :=
  ⟨(bytesOfNat 32 x ++ bytesOfNat 32 y).toArray, by simp⟩

/-- The all-zero coordinate pair is outside the curve, so it can
represent infinity in this example layout. -/
def pointBytes : Point → Vector UInt8 64
  | .infinity => pairBytes 0 0
  | .affine x y => pairBytes x y

private theorem original {x y : Nat} (hx : x < 256 ^ 32) (hy : y < 256 ^ 32) :
    (natOfBytes ((pairBytes x y).toList.take 32),
      natOfBytes ((pairBytes x y).toList.drop 32)) = (x, y) := by
  have len := bytesOfNat_length 32 x
  simp only [pairBytes, Vector.toList, List.toList_toArray]
  rw [List.take_left' len, List.drop_left' len, natOfBytes_bytesOfNat hx, natOfBytes_bytesOfNat hy]

private theorem pair_eq {a b x y : Nat} (ha : a < 256 ^ 32) (hb : b < 256 ^ 32)
    (hx : x < 256 ^ 32) (hy : y < 256 ^ 32)
    (same : (pairBytes a b).toList = (pairBytes x y).toList) : a = x ∧ b = y := by
  have h := original ha hb
  rw [same, original hx hy] at h
  exact Prod.mk.inj h.symm

/-- The representation assumption has a concrete witness independent
of any digest, signature decision or Script result. -/
theorem faithful_example : Faithful pointBytes pairBytes := by
  have prime : fieldPrime < 256 ^ 32 := by decide
  have order : groupOrder < 256 ^ 32 := by decide
  have pos : 0 < 256 ^ 32 := by decide
  have bad : ¬(Point.affine 0 0).OnCurve := by decide
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro p q hp hq same
    cases p <;> cases q
    · rfl
    · obtain ⟨a, b⟩ := pair_eq pos pos (hq.1.trans prime) (hq.2.1.trans prime) same
      rw [← a, ← b] at hq
      exact (bad hq).elim
    · obtain ⟨a, b⟩ := pair_eq (hp.1.trans prime) (hp.2.1.trans prime) pos pos same
      rw [a, b] at hp
      exact (bad hp).elim
    · obtain ⟨a, b⟩ := pair_eq (hp.1.trans prime) (hp.2.1.trans prime) (hq.1.trans prime)
        (hq.2.1.trans prime) same
      rw [a, b]
  · exact fun _ _ _ _ ha hb hx hy => pair_eq (ha.trans order) (hb.trans order)
      (hx.trans order) (hy.trans order)

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {p q : Point} {a b x y c d : Nat} {input output other key digest : List UInt8}

/-- For the same input signature object, any two normalization replies
agree on both the return code and every byte of the output. -/
theorem Faithful.normalize (rep : Faithful encode sig)
    (one : NormalizeResult sig a b input c output)
    (two : NormalizeResult sig x y input d other) : c = d ∧ output = other := by
  obtain ⟨ha, hb, src, rfl, rfl⟩ := one
  obtain ⟨hx, hy, dst, rfl, rfl⟩ := two
  obtain ⟨rfl, rfl⟩ := rep.2.2 _ _ _ _ ha hb hx hy (src.symm.trans dst)
  exact ⟨rfl, rfl⟩

/-- Reinterpreting the same verification operands cannot change the
returned code, even if the two replies use different witnesses. -/
theorem Faithful.verify (rep : Faithful encode sig)
    (one : VerifyResult encode sig p a b key input digest c)
    (two : VerifyResult encode sig q x y key input digest d) : c = d := by
  obtain ⟨⟨_, hp⟩, ha, hb, left, src, _, rfl⟩ := one
  obtain ⟨⟨_, hq⟩, hx, hy, right, dst, _, rfl⟩ := two
  have low : groupOrder / 2 < groupOrder := by decide
  have eq := rep.2.1 p q (parseSec1_onCurve hp) (parseSec1_onCurve hq) (left.symm.trans right)
  obtain ⟨rfl, rfl⟩ := rep.2.2 _ _ _ _ ha (hb.trans_lt low) hx (hy.trans_lt low)
    (src.symm.trans dst)
  rw [eq]

end BtcLean.Impl.ISA.Core.SecpParse
