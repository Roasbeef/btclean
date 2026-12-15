import BtcLean.Impl.ISA.X86.VerifyUnlockSigSpills

/-!
  # Returning from the signature builder to EvalChecksig

  The nested scratch ends immediately before the saved canary.
  The direct object and the reserved heap buffer are disjoint from
  the link and all six saved registers.

  Checked claims:
  * The saved values survive writes in these three regions.
  * The linked epilogue returns the script address to +539.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)

/-- The builder's payload phase may touch its nested call area,
the local script and the largest reserved output allocation. -/
def BodyReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (insertSP - 8) 80 a k → DisjointRead pushObject 32 a k →
    DisjointRead signatureBuffer 784 a k → readLE heap a k = readLE m a k

/-- The nested call area, local script and reserved heap bytes
exclude the live spills, TLS canary and link. -/
theorem BuilderSaved.after {heap : Memory} {r : Nat → Word}
    (h : BuilderSaved m r) (keep : BodyReads m heap) : BuilderSaved heap r := by
  unfold BodyReads at keep
  unfold BuilderSaved at *
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only [keep]

/-- The signature builder's checked epilogue returns the local
CScript in RAX at +539 with the caller's saved registers restored. -/
theorem BuilderSaved.close {r : Nat → Word}
    (h : BuilderSaved done.mem r)
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript done.mem)
    (ex : UserSpan permissions.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size)
    (pc : done.pc = coreAMD64BuildSignatureScriptBase + 194)
    (top : done.regs 4 = builderSP) (obj : done.regs 3 = pushObject)
    (fs : done.fsBase = 0x6000) (df : done.directionFlag = false) :
    ∃ last, Returns permissions done (· = last) ∧
      last.pc = coreAMD64EvalCheckSigBase + 539 ∧ last.mem = done.mem ∧
      last.fsBase = 0x6000 ∧ last.regs 4 = helperSP ∧ last.regs 0 = pushObject ∧
      last.directionFlag = false ∧
      ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → last.regs i = r i := by
  obtain ⟨guard, rb, rp, ra, rd, rc, re, link⟩ := h
  have ret := returnPayload (fs := done.fsBase) (f := done.flags) code ex top
    (readable (by decide)) (by rw [fs]; exact readable (by decide))
    (by rw [fs]; exact guard) (by rw [link]; decide)
  rw [← pc] at ret
  change Returns permissions done _ at ret
  obtain ⟨before, last, steps, decoded, jump, target, mem, tls, rsp, ax, bx, bp, a, b, c, d, _⟩ :=
    ret
  have trace : CheckedTrace permissions done last := steps.tail jump
  refine ⟨last, ⟨before, last, steps, decoded, jump, rfl⟩, target.trans link, mem,
    tls.trans fs, rsp, ax.trans obj, trace.direction.trans df, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx.trans rb
  · exact bp.trans rp
  · exact a.trans ra
  · exact b.trans rd
  · exact c.trans rc
  exact d.trans re

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
