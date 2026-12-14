import BtcLean.Impl.ISA.RV64.ExecuteVerifierTransfer

/-!
  # The final copy in the RV64 verifier constructor

  Checked claims:
  * All fourteen local slots reach the actual caller output region.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

set_option maxHeartbeats 1500000 in
-- The linked copy has fourteen load and store pairs.
/-- The caller receives a copy of all fourteen slots of the local record. -/
theorem verifierPublish
    (mapped : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier m)
    (ex : TextAccess p btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (safe : DisjointRead sp 584 btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (write : Span p.writable sp 584) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (read : Span p.readable sp 584)
    (src : r 6 = sp + 64) (dst : r 7 = sp + 304) :
    CheckedArrives p ⟨btcdRV64NewBaseSigVerifierBase + 436, r, m⟩ (fun t =>
        t.pc = btcdRV64NewBaseSigVerifierBase + 548 ∧
        t.mem = copyVerifier m (sp + 64) (sp + 304) 14 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 6 = sp + 64 ∧
        t.regs 22 = r 22 ∧ t.regs 23 = r 23) := by
  have img : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
      (copyVerifier m (sp + word 64) (sp + word 304) 0) := mapped
  iterate 14
    rv_block img
    simp only [src, dst, BitVec.add_assoc, BitVec.reduceAdd, store64]
    apply transferStep img safe read write aligned (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    intro img
  exact ⟨_, .refl, rfl, rfl, top, rfl, src, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
