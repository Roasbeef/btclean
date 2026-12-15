import BtcLean.Impl.ISA.Spend.KeyHashLegacyCallers
import BtcLean.Impl.ISA.Spend.SplitBoundary

/-!
  # Legacy caller layout boundaries

  The examples exercise the two reserved intervals, the third input
  of a transaction and the physical storage limits of the split
  caller. Storage limits alone make no claim about script validity.

  Checked claims:
  * Shifting the checker's loader field one byte forward overlaps
    its transaction pointer. The same rule detects a one-byte
    overlap at the start of the transaction arena.
  * Both callers select the last input and the complete spent amount.
  * Both script buffers may be filled to their limits simultaneously.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashLegacyCallers.Example

open BtcLean.Impl.Btcd.RiscV (readLE)
open Core.Legacy (image)
open Core.Legacy.Loader (clear)
open RV64.VerifySequenceFixture (regs)
open X86.Verify.SequencePool (registers)
open SplitBoundary (tx input)

/-- The loader accepts adjacent fields on both sides of the reserved
intervals and rejects either one-byte overlap at their lower ends. -/
theorem adjacent :
    clear (.field 0x4800 0) = true ∧ clear (.field 0x4801 0) = false ∧
    clear (.field 0x4828 0) = true ∧ clear (.field 0x23ffff8 0) = true ∧
    clear (.field 0x23ffff9 0) = false ∧ clear (.field 0x3500000 0) = true := by
  decide

private def spent : Coin :=
  ⟨⟨0x123456789abcd, ⟨⟨Script.payToPubKeyHashScript (List.replicate 20 77),
    by decide⟩⟩⟩, ⟨1, false⟩⟩

/-- After both loader installations the checker pointers select input
two of three and carry the same amount wider than 32 bits. -/
theorem lastInput :
    let sig := [1, 42, 1, 21]
    let t := tx sig (by decide)
    let fallback := image t.body 2 spent
    let pk := spent.output.scriptPubKey.code.val
    let rv := RV64.VerifySplitFixture.memoryWith fallback sig pk
    let x := X86.Verify.SequencePool.Split.memoryWith fallback sig pk
    readLE rv (regs 14 + 20) 4 = 2 ∧ readLE x (registers 8 + 20) 4 = 2 ∧
      readLE rv (regs 14 + 24) 8 = 0x123456789abcd ∧
      readLE x (registers 8 + 24) 8 = 0x123456789abcd := by
  let sig : List UInt8 := [1, 42, 1, 21]
  have pair := both (tx := tx sig (by decide)) (input := input sig (by decide))
    (i := 2) (coin := spent) ⟨by decide, by decide, by decide, by decide⟩ rfl
    (by decide) (by decide)
  exact ⟨pair.1.1.index, pair.2.1.1.index, pair.1.1.amountValue, pair.2.1.1.amountValue⟩

/-- A full unlocking page and a 10,000-byte locking script coexist
with the complete selected transaction on both targets. -/
theorem fullBuffers :
    let sig := List.replicate 3840 (77 : UInt8)
    let pk := List.replicate 10000 (79 : UInt8)
    Both (tx sig (by rw [List.length_replicate]; decide)) 2
      (input sig (by rw [List.length_replicate]; decide))
      (SplitBoundary.coin pk (by rw [List.length_replicate])) := by
  intro sig pk
  refine both ⟨by decide, by decide, ?_, by decide⟩ rfl ?_ ?_
  · change 1 + (1 + (sig.length + 0)) ≤ 2 ^ 20
    rw [List.length_replicate]
    decide
  · exact (List.length_replicate (a := (77 : UInt8))).le
  exact (List.length_replicate (a := (79 : UInt8))).le

end BtcLean.Impl.ISA.Spend.KeyHashLegacyCallers.Example
