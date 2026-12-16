import BtcLean.Impl.ISA.Spend.KeyHashAllRejections
import BtcLean.Impl.ISA.Spend.LegacyHashAllRejected
import BtcLean.Impl.ISA.Core.SecpObjects

/-!
  # Both ordinary parser failures at all four return sites

  The two fixtures isolate the parser failures. In each case the
  locking script matches the public key and the first push ends
  in method one. The public returns use the same input index and
  spent output as the independent Script check.

  Checked claims:
  * Each empty signature body or failed key reaches four false returns.
  * A concrete key representation and scratch family exhibit both cases.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script KeyHashFixture Core.SecpParse

variable {encode : Point → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The independent rejection and all four measured returns refer
to the same third input and the same ordered spent outputs. -/
def AllRejectedFour (encode : Point → Vector UInt8 64) (f : Fixture) : Prop :=
  scriptCheck .none (List.replicate 3 f.coin) 2 f.tx = false ∧
    AllRejections encode f.tx 2 f.input f.coin f.hash f.signature f.key false ∧
    AllRejectReadbacks encode f.tx 2 f.input f.coin f.hash f.signature f.key

/-- Either specified parser failure forces four rejections after
the same matching key comparison for this fixture. -/
theorem RejectFields.rejectFour {f : Fixture} (fields : RejectFields f)
    (encode : Point → Vector UInt8 64) : AllRejectedFour encode f := by
  obtain ⟨⟨_, weight, member⟩, length, last, failed⟩ := fields
  obtain ⟨verdict, runs⟩ := reject_all_four_of_weight (coins := List.replicate 3 f.coin)
    encode weight member length.symm f.selected rfl f.seq f.pk f.size f.same f.good last failed
  rw [verdict] at runs
  exact ⟨verdict, runs, runs.witness f.good⟩

/-- One spend passes key parsing and the other passes signature
parsing. Both have actual false returns on all four binaries. -/
theorem parserAll_examples :
    keyParses emptyAll.key.data = true ∧ emptyAll.signature.data.dropLast = [] ∧
    keyParses failedKeyAll.key.data = false ∧
    signatureParses failedKeyAll.signature.data.dropLast = true ∧
    AllRejectedFour pointBytes emptyAll ∧ AllRejectedFour pointBytes failedKeyAll ∧
    Nonempty X86.Verify.SequencePool.KeyHash.LegacyScratch :=
  ⟨emptyAll_fields.1, emptyAll_fields.2.1, failedKeyAll_fields.1, failedKeyAll_fields.2.1,
    emptyAll_fields.2.2.rejectFour pointBytes, failedKeyAll_fields.2.2.rejectFour pointBytes,
    X86.Verify.SequencePool.KeyHash.LegacyScratch.inhabited⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
