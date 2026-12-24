import BtcLean.Impl.ISA.TaprootMessage

/-!
  # The decisions of the btcd BIP341 signature hash

  The function tests bits of the hash type and compares the index with the
  sizes of three tables. This module relates these tests to the reference
  definitions. Nothing here depends on the architecture.

  Checked claims:
  * For each hash type that BIP341 defines, the tests of the code give the
    decisions of the reference sighash.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize

variable {p : Permissions} {I : Word → Prop} {m : Memory} {v : Args} {kind : UInt8} {i most : Nat}
  {outs : List TxOut} {q c : Word} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}

private theorem byCases {P : UInt8 → Prop}
    (all : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 0x81 ∧ P 0x82 ∧ P 0x83) (valid : isValidHashType kind = true) :
    P kind := by
  simp only [isValidHashType, Bool.or_eq_true, beq_iff_eq] at valid
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := all
  rcases valid with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> assumption

namespace Inputs

/-- The register holds the byte of the hash type. -/
theorem _root_.BtcLean.Impl.ISA.Taproot.Given.typed (h : Given p I m v kind i outs most) :
    typeWord v = kind.toBitVec.zeroExtend 64 := by
  rw [typeWord, h.type]
  bv_decide

/-- A defined hash type above 3 lies between 0x81 and 0x83. -/
theorem high (h : Inputs p I m v kind i outs q annex ext most)
    (big : ¬(typeWord v).toNat ≤ (3 : Word).toNat) :
    ¬(2 : Word).toNat < ((typeWord v + -129) <<< 32 >>> 32).toNat := by
  rw [h.typed] at big ⊢
  revert big
  exact byCases (P := fun k => ¬(k.toBitVec.zeroExtend 64).toNat ≤ (3 : Word).toNat →
    ¬(2 : Word).toNat < ((k.toBitVec.zeroExtend 64 + -129) <<< 32 >>> 32).toNat) (by decide)
    h.valid

/-- The bit 0x80 is ANYONECANPAY. -/
theorem any (h : Inputs p I m v kind i outs q annex ext most) :
    typeWord v &&& 128 = if anyoneCanPay kind then 128 else 0 := by
  rw [h.typed]
  exact byCases (P := fun k => k.toBitVec.zeroExtend 64 &&& 128 =
    if anyoneCanPay k then (128 : Word) else 0) (by decide) h.valid

/-- The output type with its lowest bit set recognizes SINGLE and NONE. -/
theorem odd (h : Inputs p I m v kind i outs q annex ext most) :
    typeWord v &&& 3 ||| 1 = 3 ↔ (isNone kind || isSingle kind) = true := by
  rw [h.typed]
  exact byCases (P := fun k => k.toBitVec.zeroExtend 64 &&& 3 ||| 1 = 3 ↔
    (isNone k || isSingle k) = true) (by decide) h.valid

/-- The low five bits recognize SINGLE. -/
theorem three (h : Inputs p I m v kind i outs q annex ext most) :
    typeWord v &&& 31 = 3 ↔ isSingle kind = true := by
  rw [h.typed]
  exact byCases (P := fun k => k.toBitVec.zeroExtend 64 &&& 31 = 3 ↔ isSingle k = true)
    (by decide) h.valid

/-- The index as a number. -/
theorem number (h : Inputs p I m v kind i outs q annex ext most) :
    v.index.toNat = i ∧ i < 2 ^ 61 := by
  have few := h.tx.ins.1
  have lt := h.index.2
  rw [h.index.1, word, BitVec.toNat_ofNat]
  omega

/-- The signed comparison with a table size. -/
theorem below (h : Inputs p I m v kind i outs q annex ext most) (size : c.toNat < 2 ^ 63) :
    v.index.toInt < c.toInt ↔ i < c.toNat := by
  have num := h.number
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

/-- The function finds that the index names an input. -/
theorem inside (h : Inputs p I m v kind i outs q annex ext most) :
    ¬(readLE m (v.tx + 16) 8 + -1).toInt < v.index.toInt := by
  have num := h.number
  have lt := h.index.2
  have few := h.tx.ins.1
  have same : (readLE m (v.tx + 16) 8).toNat = TxRead.count m (v.tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have less : (readLE m (v.tx + 16) 8 + -1).toNat = TxRead.count m (v.tx + 8) - 1 := by
    rw [BitVec.toNat_add, same, show (-1 : Word).toNat = 2 ^ 64 - 1 by decide]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

end Inputs

/-- The test of the code fails for a byte that BIP341 does not define. -/
theorem odd_type (kind : UInt8) (bad : isValidHashType kind = false) :
    ¬(kind.toBitVec.zeroExtend 64).toNat ≤ (3 : Word).toNat ∧
      (2 : Word).toNat < ((kind.toBitVec.zeroExtend 64 + -129) <<< 32 >>> 32).toNat := by
  have all : ∀ n : Fin 256, isValidHashType (UInt8.ofNat n) = false →
      ¬((UInt8.ofNat n).toBitVec.zeroExtend 64).toNat ≤ (3 : Word).toNat ∧ (2 : Word).toNat <
        (((UInt8.ofNat n).toBitVec.zeroExtend 64 + -129) <<< 32 >>> 32).toNat := by decide +kernel
  have one := all ⟨kind.toNat, kind.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at one
  exact one bad

end BtcLean.Impl.ISA.Taproot
