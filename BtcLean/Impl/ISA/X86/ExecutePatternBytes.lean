import BtcLean.Impl.ISA.X86.ExecutePatternWide
import BtcLean.Impl.ISA.X86.ExecutePatternMedium

/-!
  # The bytes written by the three signature header stores

  Checked claims:
  * The stores change only the header bytes.
  * Every header byte agrees with the independent Script encoding.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

variable {bytes : List UInt8}

/-- The actual MOVB and MOVW effects at the common append instruction. -/
def patternBytes (m : Memory) (ptr : Word) (n : Nat) : Memory :=
  if n ≤ 75 then storeLE 1 m ptr (word n)
  else if n ≤ 255 then storeLE 1 (storeLE 1 m ptr 76) (ptr + 1) (word n)
  else storeLE 2 (storeLE 1 m ptr 77) (ptr + 1) (word n)

/-- Every read disjoint from the initial header bytes is unchanged. -/
theorem patternBytes_frame (m : Memory) (ptr : Word) (limit : bytes.length ≤ 520) :
    Framed m (patternBytes m ptr bytes.length) ptr (Spend.signatureHeader bytes).length := by
  rw [Spend.signatureHeader_length limit, patternBytes]
  split_ifs
  · exact fun _ _ gap => gap.read_store _ _
  all_goals
    apply Framed.write (by decide)
    intro a k gap
    have single : DisjointRead ptr 1 a k := by simpa using gap.storeField 0 1 (by decide)
    exact single.read_store _ _

private theorem lo (n : Nat) : (word n).truncate 8 = (UInt8.ofNat n).toBitVec := by
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

private theorem hi (n : Nat) (limit : n ≤ 520) :
    (word n >>> 8).truncate 8 = (UInt8.ofNat (n / 256)).toBitVec := by
  rw [← lo]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The low byte comes first. The wider length also contributes the
byte immediately above it, accounting for lengths 256 through 520. -/
theorem patternBytes_read (m : Memory) (ptr : Word) (limit : bytes.length ≤ 520)
    (j : Nat) (hj : j < (Spend.signatureHeader bytes).length) :
    patternBytes m ptr bytes.length (ptr + word j) =
      (Spend.signatureHeader bytes)[j].toBitVec := by
  revert hj
  rw [Spend.signatureHeader_eq limit, patternBytes]
  split_ifs <;> intro hj <;> simp only [List.length_cons, List.length_nil] at hj
  all_goals
    have low : BitVec.ofNat 8 bytes.length = (UInt8.ofNat bytes.length).toBitVec := rfl
    have high := hi _ limit
    unfold word BitVec.truncate at high
    interval_cases j <;> simp [storeLE, word, low, high]

end BtcLean.Impl.ISA.X86.Execute
