import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.VerifyStackPublish

/-!
  # The code of EvalChecksig in the verifier's memory

  EvalChecksig and its callees are functions of the same pinned binary as
  VerifyScript. The caller's memory holds each of them at its linked address.

  Checked claims:
  * All functions that the helper's proof needs are loaded and executable.
  * They stay loaded while the memory above the stack page is intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open KeyHash (flagMemory)
open CheckSig (Code Linked)

variable {sig pk : List UInt8} {m heap : Memory}

/-- Every function has its linked bytes, lies above the stack page and can be
executed. -/
theorem linkedCode (m : Memory) (empty : Bool) (small : pk.length ≤ 10000) :
    Linked permissions (flagMemory m empty sig pk) := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  intro k
  have listed : (parts pk)[imageIndex k.base]? = some (.image k.base k.image) := by
    cases k <;> rfl
  refine ⟨Core.Legacy.Loader.mapped (ordered small) listed (Core.SplitScript.apart ?_), ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> exact executable (by decide +kernel) (by decide +kernel)

/-- Memory that agrees above the stack page has the same functions. -/
theorem linkedAfter (h : Linked permissions m)
    (same : ∀ a k, 0x50000 ≤ a.toNat ∧ a.toNat + k ≤ 0x4000000 → readLE heap a k = readLE m a k) :
    Linked permissions heap := fun k => by
  have range : 0x50000 ≤ k.base.toNat ∧ k.base.toNat + k.image.size ≤ 0x4000000 := by
    cases k <;> decide +kernel
  exact ⟨mapped_of_reads (h k).1 fun i less => same _ _ (by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega), (h k).2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
