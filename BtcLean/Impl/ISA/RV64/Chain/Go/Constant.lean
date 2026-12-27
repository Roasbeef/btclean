import BtcLean.Impl.ISA.RV64.Block
import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # Constants of a Go program

  The linked binary has type descriptors and other data that no function
  changes. The proofs count them among the inputs of a run.

  Checked claims:
  * A word of a constant has the value that the bytes of the binary give.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE Text.Mapped)
open BtcLean.Impl.ISA.Symbolic

/-- The bytes of a constant are in memory, and no function changes them. -/
structure Constant (S : Given) (a : Word) (bytes : Array (BitVec 8)) : Prop where
  /-- The constant is an input. -/
  own : Within S.I (a, bytes.size)
  /-- Its bytes are those of the binary. -/
  mapped : Text.Mapped a bytes S.start

variable {S : Given} {a : Word} {bytes : Array (BitVec 8)}

/-- A word of a constant. -/
theorem Constant.read (h : Constant S a bytes) (off n v : Nat)
    (value : (Nat.ble bytes.size (2 ^ 64) && Nat.ble (off + n) bytes.size &&
      Nat.beq (imageWord bytes off n) v) = true) :
    readLE S.start (a + BitVec.ofNat 64 off) n = BitVec.ofNat 64 v := by
  simp only [Bool.and_eq_true] at value
  obtain ⟨⟨fits, bound⟩, eq⟩ := value
  rw [read_image h.mapped (Nat.le_of_ble_eq_true fits) off n (Nat.le_of_ble_eq_true bound),
    ← Nat.eq_of_beq_eq_true eq, imageWord, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Equal bytes inside a constant are a constant, too. -/
theorem Constant.part (h : Constant S a bytes) (off : Nat) {piece : Array (BitVec 8)}
    (few : (Nat.ble bytes.size (2 ^ 64) && Nat.ble (off + piece.size) bytes.size) = true)
    (same : bytes.extract off (off + piece.size) = piece) :
    Constant S (a + BitVec.ofNat 64 off) piece := by
  simp only [Bool.and_eq_true] at few
  have small := Nat.le_of_ble_eq_true few.1
  have fits := Nat.le_of_ble_eq_true few.2
  have moved {j : Nat} : a + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      a + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  constructor
  · intro x hit
    refine h.own x ?_
    change (x - (a + BitVec.ofNat 64 off)).toNat < piece.size at hit
    change (x - a).toNat < bytes.size
    bv_omega
  · intro j lt
    rw [moved, h.mapped (off + j) (by omega)]
    have : piece[j]! = (bytes.extract off (off + piece.size))[j]! := by rw [same]
    rw [this, getElem!_def, getElem!_def, Array.getElem?_extract]
    rw [ite_eq_left (by omega)]

end BtcLean.Impl.ISA.RV64.Go
