import BtcLean.Impl.ISA.RV64.ExecuteSignatureLength
import BtcLean.Impl.ISA.Spend.DerWords

/-!
  # RV64 DERSIG bytes and destinations

  The caller supplies the full signature. The checker reads only
  offsets strictly below the shortened length.

  Checked claims:
  * An in-bounds byte load tests the expected tag, zero and sign bits.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open Spend Spend.DerFailure

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sig : List UInt8}

/-- The measured instruction at each failure builds that txscript error.
The final destination on success tests LOW_S. -/
def derOffset : Option DerFailure → Word
  | none => 374
  | some .tooShort => 1052
  | some .tooLong => 998
  | some .sequenceTag => 944
  | some .sequenceLength => 892
  | some .missingSTag => 838
  | some .missingSLength => 784
  | some .totalLength => 730
  | some .rTag => 676
  | some .emptyR => 622
  | some .negativeR => 568
  | some .paddedR => 198
  | some .sTag => 514
  | some .emptyS => 460
  | some .negativeS => 406
  | some .paddedS => 320

/-- Every admitted byte is readable and still equals the corresponding input byte. -/
def DerInput (p : Permissions) (m : Memory) (ptr : Word) (sig : List UInt8) : Prop :=
  ∀ j, j < sig.length - 1 → DataAccess p.readable (ptr + word j) 1 ∧
    readLE m (ptr + word j) 1 = word (value sig j)

/-- All content checks preserve the frame, thread, flags argument and memory. -/
def DerExit (m : Memory) (sp g bits : Word)
    (fault : Option DerFailure) (t : State) : Prop :=
  t.pc = btcdRV64CheckSignatureEncodingBase + derOffset fault ∧
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 5 = bits ∧ t.mem = m

/-- The checker tests the sign of the same octet BIP66 tests. -/
theorem derSign (sig : List UInt8) (j : Nat) :
    (word (value sig j) &&& 128 != 0) = true ↔ 128 ≤ value sig j := by
  unfold value
  generalize sig.getD j 0 = v
  cases v
  decide +revert +kernel

/-- Only a leading zero can require another byte for the padding test. -/
theorem derNonzero (sig : List UInt8) (j : Nat) :
    (word (value sig j) != 0) = true
      ↔ value sig j ≠ 0 := by
  rw [bne_iff_ne, ne_eq, ← beq_iff_eq, emptyTest (small sig j)]

/-- An unequal tag selects exactly the malformed branch. -/
theorem derTag (sig : List UInt8) (j : Nat) {tag : Nat} (smallTag : tag < 256) :
    (word (value sig j) != word tag) = true
      ↔ value sig j ≠ tag := by
  have bound := small sig j
  rw [bne_iff_ne, ne_eq, ← BitVec.toNat_inj]
  simp only [word, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Execute
