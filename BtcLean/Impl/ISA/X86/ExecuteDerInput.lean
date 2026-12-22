import BtcLean.Impl.ISA.X86.ExecuteSignatureLength
import BtcLean.Impl.ISA.Spend.DerWords

/-!
  # x86-64 DERSIG bytes and destinations

  The caller supplies the full signature. The checker reads only
  offsets strictly below the shortened length.

  Checked claims:
  * An in-bounds byte load tests the expected tag, zero and sign bits.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open Spend Spend.DerFailure

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {sig : List UInt8}

/-- The measured instruction at each failure builds that txscript error.
The final destination on success tests LOW_S. -/
def derOffset : Option DerFailure → Word
  | none => 452
  | some .tooShort => 1249
  | some .tooLong => 1185
  | some .sequenceTag => 1121
  | some .sequenceLength => 1058
  | some .missingSTag => 995
  | some .missingSLength => 932
  | some .totalLength => 869
  | some .rTag => 806
  | some .emptyR => 743
  | some .negativeR => 680
  | some .paddedR => 230
  | some .sTag => 617
  | some .emptyS => 554
  | some .negativeS => 491
  | some .paddedS => 389

/-- Every admitted byte is readable and still equals the corresponding input byte. -/
def DerInput (p : Permissions) (m : Memory) (ptr : Word) (sig : List UInt8) : Prop :=
  ∀ j, j < sig.length - 1 → UserSpan p.readable (ptr + word j) 1 ∧
    readLE m (ptr + word j) 1 = word (value sig j)

/-- All content checks preserve the frame, thread, flags argument and memory. -/
def DerExit (m : Memory) (sp bp g fs lo hi bits : Word)
    (fault : Option DerFailure) (t : State) : Prop :=
  t.pc = btcdAMD64CheckSignatureEncodingBase + derOffset fault ∧
  t.regs 4 = sp ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧ t.fsBase = fs ∧
  t.regs 46 = lo ∧ t.regs 47 = hi ∧ t.regs 2 = bits ∧ t.mem = m

/-- The checker tests the sign of the same octet BIP66 tests. -/
theorem derSign (sig : List UInt8) (j : Nat) :
    (!((((word (value sig j)).truncate 8 &&& -128).signExtend 64).truncate 32).zeroExtend 64 == 0) =
      true ↔ 128 ≤ value sig j := by
  unfold value
  generalize sig.getD j 0 = v
  cases v
  decide +revert +kernel

/-- Only a leading zero can require another byte for the padding test. -/
theorem derNonzero (sig : List UInt8) (j : Nat) :
    (!((((word (value sig j)).truncate 8).signExtend 64).truncate 32).zeroExtend 64 == 0) = true
      ↔ value sig j ≠ 0 := by
  unfold value
  generalize sig.getD j 0 = v
  cases v
  decide +revert +kernel

/-- An unequal tag selects exactly the malformed branch. -/
theorem derTag (sig : List UInt8) (j : Nat) {tag : Nat} (smallTag : tag < 256) :
    (!(word (value sig j) <<< 56 == word tag <<< 56)) = true
      ↔ value sig j ≠ tag := by
  have bound := small sig j
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, beq_iff_eq, ← BitVec.toNat_inj]
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

end BtcLean.Impl.ISA.X86.Execute
