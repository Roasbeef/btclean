import SailVerifyKeyHashWrite
import BtcLean.Impl.ISA.Core.LegacyCaller
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.Spend.LegacyHashAll

/-!
  # Reading the actual key from the paired RV64 caller

  A transaction fixture supplies its own third input, coin and
  checker image. The measured pointer and length at SHA-256 Write
  identify the bytes that arrived through the two unlocking pushes.

  Checked claims:
  * Reading the actual Write slice returns the original key bytes.
  * The signed ALL example reaches this boundary with its own key.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open Spend.LegacyHashExample (Fixture signedAll)

/-- The two arguments at Write point to exactly the key whose
duplicate occupies the third stack slot. -/
theorem PairedWrite.payload [Core.CallerMemory (BitVec 64)]
    {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x : State}
    (run : PairedWrite sig hash signature key ptr address array fresh x) :
    ShaReply.argument x.mem (x.regs 11) (x.regs 12) = key := by
  have bound : key.length < 2 ^ 64 := by have := run.1.input.2.2.2.1; omega
  rw [run.1.data]
  exact ShaReply.reads run.1.length bound run.1.item.2

/-- The paired verifier starts from the transaction's checker memory
and reaches Write on the key of its selected third input. -/
def SelectedWrite (f : Fixture) : Prop :=
  f.tx.body.inputs.val[2]? = some f.input ∧
    ∃ ptr address array fresh x,
      @PairedWrite (Core.Legacy.caller f.tx 2 f.coin) f.input.scriptSig.code.val
        f.hash f.signature.data f.key.data ptr address array fresh x ∧
      x.pc = coreRV64Sha256WriteBase ∧ x.regs 1 = coreRV64EvalScriptBase + 13016 ∧
      ShaReply.argument x.mem (x.regs 11) (x.regs 12) = f.key.data

/-- Each fixture supplies the two scripts and the actual selected
caller for the paired Write request. -/
theorem selected (f : Fixture) : SelectedWrite f := by
  let supplied := Core.Legacy.caller f.tx 2 f.coin
  obtain ⟨ptr, address, array, fresh, x, run⟩ := reach f.seq f.pk f.size
  exact ⟨f.selected, ptr, address, array, fresh, x, run, run.1.target, run.1.link,
    run.payload⟩

/-- The ordinary signed transaction reaches Write with the same
uncompressed public key that occurs in its unlocking script. -/
theorem signed : SelectedWrite signedAll :=
  selected signedAll

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.PairedWrite.payload
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.selected
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.signed

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
