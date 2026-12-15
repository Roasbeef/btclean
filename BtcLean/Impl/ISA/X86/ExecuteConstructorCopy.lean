import BtcLean.Impl.ISA.X86.ExecuteVerifierReturn

/-!
  # The x86-64 verifier's vector-copy fields

  Checked claims:
  * Each destination word matches the corresponding original input
    word. The copy changes no byte outside the chosen destination.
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

variable {src dst : Word}

/-- Store the first `n` words from a record or object. Each source is
disjoint from the entire destination in the checked copies. -/
def copyFields (m : Memory) (src dst : Word) : Nat → Memory
  | 0 => m
  | n + 1 => storeLE 8 (copyFields m src dst n)
    (dst + word (8 * n)) (readLE m (src + word (8 * n)) 8)

/-- Any prefix of the stores preserves the surrounding frame. -/
theorem copyFields_span (m : Memory) (src dst : Word) (n k : Nat)
    (fit : n ≤ k) (bound : k ≤ 36) :
    Framed m (copyFields m src dst n) dst (8 * k) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [copyFields]
    apply Framed.write _ (ih (by omega))
    simp only [word, BitVec.toNat_ofNat]
    omega

/-- Any prefix of the fourteen stores preserves the surrounding frame. -/
theorem copyFields_framed (m : Memory) (src dst : Word) (n : Nat) (fit : n ≤ 14) :
    Framed m (copyFields m src dst n) dst 112 :=
  copyFields_span m src dst n 14 fit (by decide)

/-- Each of the stored words reads back from its destination as
it was in the original record. -/
theorem copyFields_slot (m : Memory) (src dst : Word) (k : Nat)
    (bound : k ≤ 36) (i : Nat) (fit : i < k) :
    readLE (copyFields m src dst k) (dst + word (8 * i)) 8 =
      readLE m (src + word (8 * i)) 8 := by
  suffices ∀ n, i < n → n ≤ k →
      readLE (copyFields m src dst n) (dst + word (8 * i)) 8 =
        readLE m (src + word (8 * i)) 8 from this _ fit le_rfl
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro lower upper
    rw [copyFields]
    by_cases last : i = n
    · rw [last, Scan.read_eight]
    have away : DisjointRead (dst + word (8 * n)) 8 (dst + word (8 * i)) 8 := by
      apply DisjointRead.atOffsets
      intro j
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [away.read_store, ih (by omega) (by omega)]

/-- Each of the fourteen words reads back from its destination as
it was in the original record. -/
theorem copyFields_word (m : Memory) (src dst : Word) (i : Nat) (fit : i < 14) :
    readLE (copyFields m src dst 14) (dst + word (8 * i)) 8 =
      readLE m (src + word (8 * i)) 8 :=
  copyFields_slot m src dst 14 (by decide) i fit

end BtcLean.Impl.ISA.X86.Execute
