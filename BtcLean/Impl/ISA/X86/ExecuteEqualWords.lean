import BtcLean.Impl.ISA.X86.ExecuteRipemdFrame

/-!
  # The three unaligned comparisons of a 20-byte hash

  Checked claims:
  * Equality at the three loaded words is equivalent to equality of
    every byte, including the four bytes in the overlapping loads.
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

variable {a b : Word}

private theorem readSame {n : Nat}
    (same : ∀ i : Nat, i < n → m (a + word i) = m (b + word i)) :
    readLE m a n = readLE m b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun i hi => same i (by omega)), ← show word n =
      BitVec.ofNat 64 n from rfl, same n (by omega)]

private theorem eightEqual :
    readLE m a 8 = readLE m b 8 ↔ ∀ i : Nat, i < 8 → m (a + word i) = m (b + word i) := by
  refine ⟨?_, readSame⟩
  intro same i hi
  rw [← byteOfWord m a ⟨i, hi⟩, ← byteOfWord m b ⟨i, hi⟩, same]

/-- The words at offsets zero, eight and twelve cover exactly the 20
input bytes of the comparison. -/
theorem equalWords :
    (readLE m a 8 = readLE m b 8 ∧
      readLE m (a + 8) 8 = readLE m (b + 8) 8 ∧
      readLE m (a + 12) 8 = readLE m (b + 12) 8) ↔
    ∀ j : Nat, j < 20 → m (a + word j) = m (b + word j) := by
  have add (x : Word) (i j : Nat) : x + word i + word j = x + word (i + j) := by
    rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]
  rw [eightEqual, eightEqual, eightEqual]
  rw [show (8 : Word) = word 8 from rfl, show (12 : Word) = word 12 from rfl]
  constructor
  · rintro ⟨lo, mid, hi⟩ j bound
    by_cases fst : j < 8
    · exact lo j fst
    by_cases snd : j < 16
    · have eq := mid (j - 8) (by omega)
      rwa [add a 8, add b 8, Nat.add_sub_of_le (by omega)] at eq
    have eq := hi (j - 12) (by omega)
    rwa [add a 12, add b 12, Nat.add_sub_of_le (by omega)] at eq
  intro all
  refine ⟨fun i hi => all i (by omega), ?_, ?_⟩
  · intro i hi
    rw [add a 8, add b 8]
    exact all _ (by omega)
  intro i hi
  rw [add a 12, add b 12]
  exact all _ (by omega)

end BtcLean.Impl.ISA.X86.Execute
