import BtcLean.Impl.ISA.RV64.EvalCopySite
import BtcLean.Impl.ISA.RV64.VerifyFalse
import BtcLean.Impl.ISA.RV64.VerifySuffix

/-!
  # The RV64 verifier's copy environment

  The first evaluation and both initialization sequences supply the
  empty main stack. The selected locking script has one byte, OP_0.
  All addresses use the load bias of the original verifier.

  Checked claims:
  * The stack copy helper is available after the first evaluation.
  * The loaded size factors and guard survive the preceding writes.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {s : State} {r : Nat → Word}
  {bias base sp guard canary : Word} {live remaining : Word → Prop}

/-- The verifier and interpreter protect the active stack and code
through the allocation. Only the verifier remains live at release. -/
structure Zero (p : Permissions) (live remaining : Word → Prop) (m : Memory)
    (bias sp guard canary : Word) (r : Nat → Word) : Prop where
  /-- Every byte needed at release was already live at allocation. -/
  subset : ∀ a, remaining a → live a
  /-- The verifier code stays live through cleanup. -/
  verifier : Span remaining (bias + coreRV64VerifyScriptBase) verdictCode.size
  /-- The mapped delete call releases the stack element. -/
  release : LoadedText p remaining m sp (r 15) (bias + coreRV64SizedDeleteBase)
    coreRV64SizedDelete
  /-- The caller's frame and supplied status word survive both calls. -/
  frame : Span remaining sp 720 ∧ (r 15 ≠ 0 → Span remaining (r 15) 4)
  /-- The guard stays live at the release. -/
  key : Span remaining guard 8
  /-- The interpreter's frame, code and stack header are live through allocation. -/
  reserved : Eval.Numeric.LiveExit live (bias + coreRV64EvalScriptBase) (child sp) (sp + 56) (r 15)
  /-- The helper works with a null insertion position and a distinct vector source. -/
  copy : StackCopy.Inputs p live m
    (Eval.Copy.arguments (bias + coreRV64EvalScriptBase) (child sp) (sp + 56))
    (bias + coreRV64StackCopyBase) (child sp + -112) guard canary
  /-- The helper code is outside the verifier and interpreter writes. -/
  helper : Outside sp (r 15) (bias + coreRV64StackCopyBase) coreRV64StackCopy.size
  /-- The allocator code also survives the verifier prefix. -/
  alloc : Outside sp (r 15) (bias + coreRV64OperatorNewBase) coreRV64OperatorNew.size
  /-- The reciprocal is separate from verifier and interpreter writes. -/
  inv : Outside sp (r 15) (bias + coreRV64InverseThreeBase) coreRV64InverseThree.size
  /-- The maximum element count is also separate from writes. -/
  maximum : Outside sp (r 15) (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size
  /-- The allocator preserves the loaded guard pointer. -/
  cell : Span live (bias + coreRV64EvalScriptBase + 0x6bba48#64) 8
  /-- The allocator preserves the reciprocal for the stack limit check. -/
  factor : Span live (bias + coreRV64InverseThreeBase) coreRV64InverseThree.size

/-- The helper resources survive initialization even when the main
stack already contains items. -/
theorem Zero.siteAt (h : Zero p live remaining m bias sp guard canary r)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (dst : s.regs 10 = sp + 56) (fields : Fields sp (r 15) s.regs)
    (keep : Preserved sp (r 15) m s.mem) :
    Eval.Copy.Site p live s.mem s.regs (bias + coreRV64EvalScriptBase)
      (child sp) guard canary := by
  have status := fields.2
  have cur := env.after keep
  obtain ⟨location, cell, factor⟩ := Eval.copyTarget bias
  obtain ⟨inv, max, alloc⟩ := StackCopy.addresses bias
  have inverse : bias + coreRV64StackCopyBase + 0x2f6bca#64 = bias + coreRV64InverseThreeBase :=
    inv
  have maximum : bias + coreRV64StackCopyBase + 0x2f9a5a#64 = bias + coreRV64VectorMaxBase :=
    max
  have a := h.copy
  rw [location] at cell factor
  refine ⟨?_, ?_, ?_, ?_, ?_, h.cell, ?_⟩
  · rw [dst, status]
    exact h.reserved
  · rw [dst, location]
    have safe := h.alloc
    rw [← alloc] at safe
    refine ⟨⟨a.code.span, a.code.apart, keep.mapped h.helper a.code.mapped⟩,
      ⟨a.alloc.span, a.alloc.apart, keep.mapped safe a.alloc.mapped⟩, a.exec, a.entry,
      a.stack, a.aligned, a.link, a.frame, a.read, a.write, ⟨a.cell.1, ?_, a.cell.2.2⟩,
      ⟨keep.mapped ?_ a.inv.1, a.inv.2⟩, ⟨keep.mapped ?_ a.maximum.1, a.maximum.2⟩,
      a.stackVec, a.point, a.source, a.key.1, a.key.2.1, cur.value.2.1, a.key.2.2.2⟩
    · rw [cell]
      exact cur.ptr.2.1
    · rw [inverse]
      exact h.inv
    · rw [maximum]
      exact h.maximum
  · rw [dst]
    unfold Eval.Outside
    rcases fields.1 with data | data <;>
      rw [data, status, BitVec.add_assoc, BitVec.add_assoc] <;>
      exact ⟨DisjointRead.atOffsets _ (by decide), DisjointRead.atOffsets _ (by decide),
        fun nz => (env.status nz).2.1.field 56 24 (by decide)⟩
  · rw [location, inverse]
    exact ⟨h.inv.2.1, fields.outside h.inv⟩
  · rw [location, maximum]
    exact ⟨h.maximum.2.1, fields.outside h.maximum⟩
  · rw [← factor, inverse]
    exact h.factor

/-- The active stack, data record and status of either verifier call
supply the helper inputs when the main stack starts empty. -/
theorem Zero.inputsAt (h : Zero p live remaining m bias sp guard canary r)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (dst : s.regs 10 = sp + 56) (fields : Fields sp (r 15) s.regs)
    (intact : Intact r sp canary m s.mem) :
    Eval.Copy.Inputs p live s.mem s.regs (bias + coreRV64EvalScriptBase)
      (child sp) guard canary := by
  have site := h.siteAt env dst fields intact.1
  obtain ⟨_, headers, _⟩ := intact
  refine ⟨site.reserved, site.copy, ?_, site.separate, site.inv, site.maximum, site.cell,
    site.factor⟩
  rw [dst, Output.Header, BitVec.add_assoc, BitVec.add_assoc]
  exact ⟨headers.1, headers.2.1, headers.2.2.1⟩

/-- The verifier's second call supplies the empty main stack, intact
copy helper inputs and initialized guard required for OP_0. -/
theorem Zero.inputs (h : Zero p live remaining m bias sp guard canary r)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem) :
    Eval.Copy.Inputs p live s.mem s.regs (bias + coreRV64EvalScriptBase)
      (child sp) guard canary := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  exact h.inputsAt env dst ⟨.inr data, status⟩ intact

end BtcLean.Impl.ISA.RV64.Verify
