import BtcLean.Impl.ISA.Spend.TxInstalled
import BtcLean.Impl.ISA.Spend.TxGaps
import BtcLean.Impl.ISA.Spend.SequenceWitnessFields

/-!
  # Both script slices and the selected witness count

  The constructor can read a nonempty unlocking script before
  rejecting an unexpected witness. Its existing script layout
  leaves the witness header in the selected input unchanged.

  Checked claims:
  * Every bounded pair of scripts admits the observed witness count.
  * The constructor reads that count through the selected input.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open RV64.EngineWitness (Segment old low high live separate)
open Tokenizer (word)

variable {sig pk : List UInt8} {i count n : Nat} {images : List Segment} {m : Memory}

set_option maxRecDepth 32768

/-- The selected input supplies both the unlocking slice and
the witness length. Only the length of the witness is read. -/
def WitnessCaller (m : Memory) (i count n : Nat) (sig pk : List UInt8)
    (images : List Segment) : Prop :=
  Segment.Installed m (SplitFixture.parts i count sig pk images) ∧
  readLE m 0x4048 8 = word n

namespace WitnessCaller

/-- The witness length fits between the selected script header and
the sequence number. Installing both scripts and the linked images
over that length preserves every byte of the length. -/
theorem place (valid : i < count) (fit : count ≤ 2 ^ 21)
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (code : Segment.ordered 0xf000 (images ++ [.field 0x1000000 0x4000]) = true)
    (n : Nat) (base : Memory) :
    WitnessCaller (Segment.loadWith (Segment.loadWith base [.field 0x4048 (word n)])
      (SplitFixture.parts i count sig pk images)) i count n sig pk images := by
  refine ⟨.overlay (SplitFixture.ordered valid fit sigSmall pkSmall code), ?_⟩
  let saved := Segment.loadWith base [.field 0x4048 (word n)]
  have same (k : Nat) (hk : k ≤ 8) :
      readLE (Segment.loadWith saved (SplitFixture.parts i count sig pk images)) 0x4048 k =
        readLE saved 0x4048 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hole : TxFixture.Gap i ((0x4048 : Word) + word k).toNat := by
        rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        change TxFixture.Gap i ((0x4048 + k) % 2 ^ 64)
        unfold TxFixture.Gap
        omega
      rw [readLE, readLE, ih (by omega), TxFixture.gap valid fit sigSmall pkSmall code hole]
  refine (same 8 le_rfl).trans ?_
  exact Segment.readFieldWith (i := 0) (lower := 0) (parts := [.field 0x4048 (word n)])
    rfl rfl

/-- Both calling conventions use the selected slot to reach the
same witness length. All four reads survive allocation. -/
theorem observed {permit : Word → Nat → Prop}
    (caller : WitnessCaller m i count n sig pk images)
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (access : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0x2000000 → permit a 8)
    (fits : n < 2 ^ 63) :
    (SplitFixture.entryIn valid fit caller.1 access).WitnessFields live n := by
  have h := SequenceFixture.slot valid fit
  refine ⟨⟨access 0x4048 (by decide) (by decide),
    separate (b := 0x4048) (by decide) (by decide) (by decide), caller.2⟩,
    fits, low (by decide), low (by decide), ?_, low (a := 0x4048) (by decide)⟩
  change RV64.Span live (0x1000000 + (word i <<< 3)) 8
  apply high
  · exact (by decide : old.toNat ≤ 0x1000000).trans (h.1.symm ▸ Nat.le_add_right _ _)
  exact h.2.2.trans (by decide)

end WitnessCaller

end BtcLean.Impl.ISA.Spend
