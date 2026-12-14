import BtcLean.Impl.ISA.RV64.VerifyCountData
import BtcLean.Impl.ISA.RV64.EvalNops

/-!
  # Running OP_NOPs with an inherited RV64 stack

  The interpreter counts both stacks on every iteration. Only the
  auxiliary stack starts empty by construction. The verifier can use
  the main vector returned by the first script in the next one.

  Checked claims:
  * The header and linked constants supply the inputs at any initial
    depth up to 1000.
  * A legal sequence of OP_NOPs returns true to either call site
    and preserves the caller's headers, flags and disjoint memory.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {s : State}
  {bias eval sp guard canary fn data stop start link obj record : Word} {depth count : Nat}

/-- The main vector's two cursors give the stack depth used by the
operation loop, independently of the contents of the elements. -/
theorem CountData.withDepth (h : CountData p m eval sp (r 15))
    (frames : Frames p sp) (env : Environment p m eval sp (r 15) guard canary)
    (dst : regs 10 = sp + 56) (fields : Fields sp (r 15) regs)
    (limit : depth ≤ 1000) (first : readLE m (sp + 56) 8 = start)
    (last : readLE m (sp + 64) 8 = start + word (24 * depth)) :
    Eval.NopInputs p m regs eval (child sp) := by
  obtain ⟨read, aligned, separate, lower⟩ := mainStackAccess frames env dst fields
  refine ⟨h.table, h.read, ⟨⟨h.safe.1.2.1, fields.outside h.safe.1⟩, h.safe.2⟩,
    h.inverse, h.invRead, ⟨⟨h.invSafe.1.2.1, fields.outside h.invSafe.1⟩, h.invSafe.2⟩,
    read, aligned, ⟨separate, lower⟩, start, depth, limit, ?_, ?_⟩
  · rw [dst, first]
  · rw [dst, BitVec.add_assoc]
    exact last

/-- With at most 1000 stack elements, either interpreter call on
one through 201 OP_NOPs returns true without changing the vector
headers, its caller's saved values or any disjoint reads. -/
theorem evaluateNops (loaded : Loaded p s.mem bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r link obj record s)
    (even : link &&& ~~~1 = link) (fields : Fields sp (r 15) s.regs)
    (script : Locking p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard obj
      data stop (List.replicate (count + 1) 97))
    (limit : count < 201) (readable : Span p.readable data (count + 1))
    (apart : DisjointRead (child sp + -112) 112 obj 32)
    (constants : CountData p s.mem (bias + coreRV64EvalScriptBase) sp (r 15))
    (saved : Saved s.mem sp canary r)
    (small : depth ≤ 1000) (first : readLE s.mem (sp + 56) 8 = start)
    (last : readLE s.mem (sp + 64) 8 = start + word (24 * depth)) :
    CheckedArrives p s (fun t => t.regs 18 = s.regs 18 ∧
      t.pc = bias + coreRV64VerifyScriptBase + link ∧ t.regs 10 = 1 ∧ t.regs 26 = sp + 56 ∧
      Live r sp guard t.regs ∧ readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 ∧
      Keeps sp 56 104 s.mem t.mem ∧ Saved t.mem sp canary r ∧
      ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
        readLE t.mem a n = readLE s.mem a n) := by
  have ⟨target, ret, dst, object, _, _, _, _, _, vector, live⟩ := call
  have prog := script.programAt loaded frames env call even fields (fun _ _ _ => rfl)
  have inputs := constants.withDepth frames env dst fields small first last
  have done := Eval.returns_nops prog inputs (object.symm ▸ apart) readable limit
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  rw [entry] at done
  obtain ⟨before, t, body, _, step, pc, restored, yes, heap, frame, status⟩ := done
  obtain ⟨_, top, gp, tp, s0, s1, s2, s3, s4, _, _, s7, s8, _, s10, _⟩ := restored
  refine ⟨t, body.tail step, s2, pc.trans ret, yes, s10.trans vector, ?_,
    readerWrites (code := 0) env fields saved frame status⟩
  simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using live

end BtcLean.Impl.ISA.RV64.Verify
