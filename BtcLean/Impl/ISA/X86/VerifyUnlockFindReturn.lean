import BtcLean.Impl.ISA.X86.VerifyUnlockFindPublish

/-!
  # The deletion helper returns to EvalChecksig

  Both publication paths share the actual epilogue. The saved
  words bind the registers to the same caller that supplied
  the two scripts at entry.

  Checked claims:
  * The original +552 return address is consumed by RET.
  * The restored registers and count belong to the same execution.
  * The reported length and live bytes describe the inline script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

/-- A checked return with the updated script and deletion count. -/
structure FindReturned (r : Nat → Word) (bytes : List UInt8) (deleted : Nat)
    (s t : State) : Prop where
  /-- The epilogue executes its linked RET. -/
  run : Returns permissions s (· = t)
  /-- The continuation is exactly the instruction after CALL. -/
  pc : t.pc = coreAMD64EvalCheckSigBase + 552
  /-- The epilogue does not write to memory. -/
  mem : t.mem = s.mem
  /-- The outer stack, guard base and forward direction are restored. -/
  frame : t.regs 4 = helperSP ∧ t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- The machine returns the deletion count in RAX. -/
  count : t.regs 0 = word deleted
  /-- All six callee-saved registers retain their incoming values. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j
  /-- The caller's script object still uses its direct storage. -/
  storage : Core.Storage t.mem scriptCode scriptCode bytes.length
  /-- The returned object's live bytes are exactly the result. -/
  script : Core.ScriptRange t.mem scriptCode (scriptCode + word bytes.length) bytes

/-- The saved guard and return word supply the checked epilogue,
carrying the actual count and published script to EvalChecksig. -/
theorem FindPrepared.finish (h : FindPrepared r bytes deleted s)
    (narrow : bytes.length ≤ 25) (bound : deleted ≤ 1) :
    ∃ t, FindReturned r bytes deleted s t := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, guard, bx, bp, a, b, c, d, link⟩ := h.saved
  have run := returnCount (fs := s.fsBase) (f := s.flags) h.code ex h.frame.1
    (readable (by decide)) (readable (by rw [h.frame.2.1]; decide))
    (by rw [h.frame.2.1]; exact guard) (by rw [link]; decide) h.count bound
  obtain ⟨before, t, steps, decoded, jump, target, mem, tls, rsp, ax, rb, rp,
    x12, x13, x14, x15, _⟩ := id run
  rw [← h.pc] at steps
  have trace : CheckedTrace permissions s t := steps.tail jump
  refine ⟨t, ⟨before, t, steps, decoded, jump, rfl⟩, target.trans link, mem,
    ⟨rsp, tls.trans h.frame.2.1, trace.direction.trans h.frame.2.2⟩, ax, ?_,
    .inl ⟨by rw [mem]; exact h.length, by omega, rfl⟩, by rw [mem]; exact h.script⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rb.trans bx
  · exact rp.trans bp
  · exact x12.trans a
  · exact x13.trans b
  · exact x14.trans c
  exact x15.trans d

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
