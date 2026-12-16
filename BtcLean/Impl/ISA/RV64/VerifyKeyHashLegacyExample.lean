import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyResume
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedExample
import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # A reached RV64 SINGLE return with an empty signature payload

  Input two of the shared example carries a single 0x83 byte. The
  missing output selects the legacy one. The signature vector becomes
  empty before the call and is still empty when the checker resumes.

  Checked claims:
  * The actual returned digest is one and the next signature test is false.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Example

open BtcLean.Impl.Btcd.RiscV
open Core.Legacy (caller)
open Spend.LegacyHashExample

set_option maxRecDepth 32768

/-- A one-byte SINGLE signature reaches a real hash return with all
32 constant bytes. The remaining empty signature fails the local test. -/
theorem singleton_returns :
    ∃ entry out, Reached singleton 0x83 entry ∧
      SinglePath singleton.tx.body 2 0x83 entry out ∧
      HashPost entry out Script.Sighash.one ∧
      Core.Legacy.Readback.item out.mem (out.regs 9) = [] ∧ returnedTest out = false := by
  let supplied := caller singleton.tx 2 singleton.coin
  obtain ⟨data, _, _, single, missing⟩ := singleton_fields
  obtain ⟨entry, hit, empty, _⟩ := singleton_missing
  have prev := hit
  obtain ⟨_, _, _, _, _, _, _, call, _⟩ := prev
  obtain ⟨out, path, post⟩ := call.single singleton.limits singleton.selected singleton.size
    single missing
  have resume := post.resume call singleton.size singleton.good (by rw [data]; decide)
  have short := Core.Legacy.Readback.readItem resume.shorter (by rw [empty]; decide)
  rw [empty] at short
  rw [Script.Sighash.legacy_single_bug _ _ (hashType := (0x83 : UInt8).toUInt32)
    single missing] at post
  refine ⟨entry, out, hit, path, post, short, ?_⟩
  rw [returnedTest, Core.Legacy.Readback.resultTest, short]
  exact Spend.verifyEncoded_of_failed_parse (.inr (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Example
