import BtcLean.Impl.ISA.SpentKind

/-!
  # The flags of newTxSigHashes

  newTxSigHashes looks at each input and sets two flags. One flag tells that an
  input needs the version 0 rules, and the other flag tells that an input needs
  the Taproot rules. This module states what the flags say about the first
  inputs. It does not depend on the architecture.

  Checked claims:
  * The flags stay correct when the function looks at one more input.
-/

namespace BtcLean.Impl.ISA.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

variable {start : Memory} {tx ptr v0 v1 w0 w1 : Word} {k : Nat}

/-- The output that input `j` spends. -/
abbrev spentRow (start : Memory) (ptr : Word) (j : Nat) : Word :=
  readLE start (ptr + word (8 * j)) 8

/-- The flags cover the first `k` inputs. -/
def Covers (start : Memory) (tx ptr v0 v1 : Word) (k : Nat) : Prop :=
  ∀ j, j < k → (¬TapAt start (spentRow start ptr j) → v0 &&& 0xff ≠ 0) ∧
    (TapAt start (spentRow start ptr j) → ¬NullAt start (TxRead.entry start (tx + 8) j) →
      v1 &&& 0xff ≠ 0)

/-- One more input. -/
theorem Covers.next (h : Covers start tx ptr v0 v1 k) (old : v0 &&& 0xff ≠ 0 → w0 &&& 0xff ≠ 0)
    (new : v1 &&& 0xff ≠ 0 → w1 &&& 0xff ≠ 0)
    (one : ¬TapAt start (spentRow start ptr k) → w0 &&& 0xff ≠ 0)
    (two : TapAt start (spentRow start ptr k) → ¬NullAt start (TxRead.entry start (tx + 8) k) →
      w1 &&& 0xff ≠ 0) : Covers start tx ptr w0 w1 (k + 1) := by
  intro j lt
  by_cases last : j = k
  · subst last
    exact ⟨one, two⟩
  have ⟨left, right⟩ := h j (by omega)
  exact ⟨fun no => old (left no), fun yes no => new (right yes no)⟩

end BtcLean.Impl.ISA.SigHashes
