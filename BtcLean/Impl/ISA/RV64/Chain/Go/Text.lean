import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # Byte strings among the inputs of a Go function

  A script, a hash or a witness item is a range of bytes that no function
  changes.

  Checked claims:
  * `Text.left`, `Text.right`: the two parts of a byte string are byte strings.
  * `Text.bytes`: the memory still has the bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The input range at `d` holds these bytes. -/
structure Text (G : Program) (S : Given) (d : Word) (bytes : List UInt8) : Prop where
  /-- The bytes can be read. -/
  shown : Shown G.p.readable 1 (d, bytes.length)
  /-- No function changes them. -/
  own : Within S.I (d, bytes.length)
  /-- Their values. -/
  value : ∀ j (h : j < bytes.length), S.start (d + BitVec.ofNat 64 j) = bytes[j].toBitVec

variable {G : Program} {S : Given} {d : Word} {xs ys : List UInt8}

/-- The front of a byte string. -/
theorem Text.left (h : Text G S d (xs ++ ys)) : Text G S d xs := by
  obtain ⟨shown, own, value⟩ := h
  rw [List.length_append] at shown own
  refine ⟨⟨shown.aligned, ?_⟩, own.part (.head (Nat.le_add_right _ _)), fun j lt => ?_⟩
  · have := shown.read.field 0 xs.length (by omega)
    rwa [BitVec.add_zero] at this
  · exact (value j (by rw [List.length_append]; omega)).trans (by rw [List.getElem_append_left lt])

/-- The rest of a byte string. -/
theorem Text.right (h : Text G S d (xs ++ ys)) : Text G S (d + BitVec.ofNat 64 xs.length) ys := by
  obtain ⟨shown, own, value⟩ := h
  rw [List.length_append] at shown own
  have low : (BitVec.ofNat 64 xs.length).toNat ≤ xs.length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  refine ⟨⟨Nat.mod_one _, ?_⟩, own.part (Part.at_ (s := (d, _)) _ _ (by
    dsimp only; omega)), fun j lt => ?_⟩
  · exact shown.read.field _ _ (by omega)
  · have := value (xs.length + j) (by rw [List.length_append]; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]

/-- The memory still has the bytes. -/
theorem Text.bytes {m : Memory} (h : Text G S d xs) (still : Still S.I S.start m) :
    Symbolic.Bytes m d xs := fun i lt =>
  (still _ (h.own _ (hits_offset lt))).trans (h.value i lt)

end BtcLean.Impl.ISA.RV64.Go
