import BtcLean.Impl.ISA.RV64.ExecuteVerifierCopy

/-!
  # The local copy in the RV64 verifier constructor

  Checked claims:
  * Each paired read and write advances a symbolic copy.
  * The local copy reaches the real test of the returned error tag.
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

/-- A decoded load and store advance the symbolic memory by one slot. -/
theorem transferStep {pc x z : Word} {src dst j : Nat} {post : State → Prop}
    (code : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
      (copyVerifier m (sp + word src) (sp + word dst) j))
    (safe : DisjointRead sp 584 btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (read : Span p.readable sp 584) (write : Span p.writable sp 584)
    (aligned : sp.toNat % 8 = 0)
    (load : x = word (src + 8 * j)) (save : z = word (dst + 8 * j))
    (fits : x.toNat + 8 ≤ 584) (div : x.toNat % 8 = 0)
    (room : z.toNat + 8 ≤ 584) (slot : z.toNat % 8 = 0)
    (go : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
      (copyVerifier m (sp + word src) (sp + word dst) (j + 1)) →
      CheckedArrives p
        ⟨pc, r, copyVerifier m (sp + word src) (sp + word dst) (j + 1)⟩ post) :
    DataAccess p.readable (sp + x) 8 ∧ DataAccess p.writable (sp + z) 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 (copyVerifier m (sp + word src) (sp + word dst) j)
        (sp + z) (readLE (copyVerifier m (sp + word src) (sp + word dst) j) (sp + x) 8)⟩ post := by
  refine ⟨Spend.rvSlot read aligned fits (by decide) div, ?_⟩
  apply frameStore code safe write aligned room slot
  have step : copyVerifier m (sp + word src) (sp + word dst) (j + 1) =
      storeLE 8 (copyVerifier m (sp + word src) (sp + word dst) j) (sp + z)
        (readLE (copyVerifier m (sp + word src) (sp + word dst) j) (sp + x) 8) := by
    rw [copyVerifier, load, save]
    simp only [word, BitVec.ofNat_add, BitVec.add_assoc]
  rw [← step]
  exact go

set_option maxHeartbeats 1500000 in
-- The linked copy has fourteen load and store pairs.
/-- The local copy reads each prior store from the parser's spills. -/
theorem verifierTransfer
    (mapped : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier m)
    (ex : TextAccess p btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (safe : DisjointRead sp 584 btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (write : Span p.writable sp 584) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (read : Span p.readable sp 584)
    (src : r 7 = sp + 176) (dst : r 6 = sp + 64) :
    CheckedArrives p ⟨btcdRV64NewBaseSigVerifierBase + 170, r, m⟩ (fun t =>
        t.pc = btcdRV64NewBaseSigVerifierBase + 282 ∧
        t.mem = copyVerifier m (sp + 176) (sp + 64) 14 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 6 = sp + 64 ∧
        t.regs 22 = r 22 ∧ t.regs 23 = r 23) := by
  have img : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
      (copyVerifier m (sp + word 176) (sp + word 64) 0) := mapped
  iterate 14
    rv_block img
    simp only [src, dst, BitVec.add_assoc, BitVec.reduceAdd, store64]
    apply transferStep img safe read write aligned (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    intro img
  exact ⟨_, .refl, rfl, rfl, top, rfl, dst, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
