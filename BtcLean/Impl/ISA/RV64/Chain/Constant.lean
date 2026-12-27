import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64

/-!
  # Constants and record counts in Core on RV64

  The number of records in a vector is the size in bytes divided by the size
  of a record. The compiler shifts by three and multiplies with an inverse
  modulo 2^64 that it loads from the read-only data of the binary.

  Checked claims:
  * A constant of the binary survives every change of writable bytes.
  * `count_rows`: the shift and the product give the number of records.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE Text.Mapped Text.text)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {m heap : Memory} {a b : Word} {code : Array (BitVec 8)}

/-- Read-only bytes of the binary. -/
structure Constant (p : Permissions) (a : Word) (code : Array (BitVec 8)) (m : Memory) : Prop where
  /-- The range. -/
  given : Given p 8 (a, code.size)
  /-- The contents. -/
  bytes : Text.Mapped a code m

/-- Constants survive changes of writable bytes. -/
theorem Constant.frozen (h : Constant p a code m) (keep : Frozen p m heap) :
    Constant p a code heap :=
  ⟨h.given, fun i lt => (h.given.byte keep lt).trans (h.bytes i lt)⟩

/-- A constant of eight bytes as a word. -/
theorem Constant.word (h : Constant p a code m) (size : code.size = 8) {v : Word}
    (value : readLE (Text.text 0 code) (BitVec.ofNat 64 0) 8 = v) :
    Shown p.readable 8 (a, 8) ∧ Fixed p.writable (a, 8) ∧ readLE m a 8 = v := by
  obtain ⟨⟨shown, fixed⟩, bytes⟩ := h
  have read := read_image bytes (by omega) 0 8 (by omega)
  rw [size] at shown fixed
  refine ⟨shown, fixed, ?_⟩
  rwa [BitVec.add_zero, value] at read

/-- The inverses for the sizes of inputs, outputs and witness items. -/
structure Inverses (p : Permissions) (m : Memory) : Prop where
  /-- One thirteenth. An input has 104 bytes. -/
  input : Constant p coreRV64PerInputBase coreRV64PerInput m
  /-- One fifth. An output has 40 bytes. -/
  output : Constant p coreRV64PerOutputBase coreRV64PerOutput m
  /-- One third. An item has 24 bytes. -/
  item : Constant p coreRV64PerItemBase coreRV64PerItem m

/-- The inverses survive changes of writable bytes. -/
theorem Inverses.frozen (h : Inverses p m) (keep : Frozen p m heap) : Inverses p heap :=
  ⟨h.input.frozen keep, h.output.frozen keep, h.item.frozen keep⟩

/-- The three words. -/
theorem Inverses.words (h : Inverses p m) :
    (Shown p.readable 8 (9417776#64, 8) ∧ Fixed p.writable (9417776#64, 8) ∧
      readLE m 9417776#64 8 = 5675921253449092805#64) ∧
    (Shown p.readable 8 (9389240#64, 8) ∧ Fixed p.writable (9389240#64, 8) ∧
      readLE m 9389240#64 8 = 14757395258967641293#64) ∧
    (Shown p.readable 8 (9389256#64, 8) ∧ Fixed p.writable (9389256#64, 8) ∧
      readLE m 9389256#64 8 = 12297829382473034411#64) :=
  ⟨Constant.word (code := coreRV64PerInput) h.input (by decide) (by decide),
    Constant.word (code := coreRV64PerOutput) h.output (by decide) (by decide),
    Constant.word (code := coreRV64PerItem) h.item (by decide) (by decide)⟩

/-- The number of records of `8 * k` bytes. -/
theorem count_rows {k i n : Nat} (inverse : k * i % 2 ^ 64 = 1) (small : 8 * k * n < 2 ^ 63) :
    (BitVec.ofNat 64 (8 * k * n)).sshiftRight 3 * BitVec.ofNat 64 i = BitVec.ofNat 64 n := by
  have shift : (BitVec.ofNat 64 (8 * k * n)).sshiftRight 3 = BitVec.ofNat 64 (k * n) := by
    apply BitVec.eq_of_toInt_eq
    rw [Nat.mul_assoc] at small ⊢
    rw [BitVec.toInt_sshiftRight, toInt_small small, toInt_small (by omega),
      Int.shiftRight_eq_div_pow]
    omega
  rw [shift, ← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show k * n * i = k * i * n by ring, Nat.mul_mod,
    inverse, Nat.one_mul, Nat.mod_mod]

end BtcLean.Impl.ISA.RV64.Chain
