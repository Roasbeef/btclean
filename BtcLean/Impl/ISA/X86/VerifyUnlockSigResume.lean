import BtcLean.Impl.ISA.X86.VerifyUnlockSigRestore
import BtcLean.Impl.ISA.X86.EvalInsertReturn

/-!
  # The matched inline insertion returns to its builder

  The continuation is a function of the measured signature length.
  The epilogue checks the saved guard and recovers that continuation
  from the original call slot.

  Checked claims:
  * The checked helper traces and concrete copy reply compose through RET.
  * All callee-saved registers and the original builder stack are restored.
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

/-- The linked insertion crosses the actual memmove transfer and
returns to the selected continuation with the entry registers restored. -/
structure InsertReturn (n : Nat) (z out : State) : Prop where
  /-- The checked call, copy response and linked return share their states. -/
  via : ∃ stub back, CheckedTrace permissions z stub ∧ AtShift insertSP 0 z stub ∧
    EmptyShift stub back ∧ Returns permissions back (· = out)
  /-- The return PC selects the measured prefix width. -/
  pc : out.pc = coreAMD64BuildSignatureScriptBase + continuation n
  /-- The original thread pointer survives. -/
  tls : out.fsBase = z.fsBase
  /-- The stack now points at the builder's locals. -/
  top : out.regs 4 = builderSP
  /-- The original callee-saved registers are restored. -/
  kept : ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → out.regs i = z.regs i
  /-- The checked writes fix the entire resulting memory. -/
  mem : out.mem = inserted z
  /-- The direction flag stays clear. -/
  direction : out.directionFlag = false

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked epilogue succeeds on the measured original frame and
returns to the actual CScript builder for every allowed prefix width. -/
theorem SignatureInsert.resume
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (size : hash.length = 20) :
    ∃ out, InsertReturn signature.length z out := by
  obtain ⟨stub, path, point, resolved⟩ := h.shift size
  obtain ⟨back, reply⟩ := h.emptyShift path point resolved
  obtain ⟨done, run, pc, fs, heap, top, tail⟩ := h.store path point reply
  obtain ⟨guard, link, valid⟩ := h.links point
  have ex := h.arguments.2.1
  have code := Eval.preserve path h.image ex
  rw [← reply.mem] at code
  have ret := Eval.InlineInsert.finish (fs := done.fsBase) (f := done.flags)
    (Eval.preserve run code ex) ex top (readable (by decide))
    (by rw [fs, h.called.tls, h.start.path.tls]; exact readable (by decide))
    (by rw [fs, heap]; exact guard) (by rw [heap]; exact valid)
  rw [← pc] at ret
  obtain ⟨before, out, steps, decoded, jump, target, mem, tls, rsp, bx, bp, a, b, c, last, _⟩ :=
    Returns.prepend run ret
  have trace : CheckedTrace permissions back out := steps.tail jump
  rw [heap] at target mem bx bp a b c
  obtain ⟨_, rb, rp, ra, rd, rc⟩ := inserted_saved z
  refine ⟨out, ⟨stub, back, path, point, reply, ⟨before, out, steps, decoded, jump, rfl⟩⟩,
    target.trans link, tls.trans fs, rsp, ?_, mem, trace.direction.trans reply.direction⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx.trans rb
  · exact bp.trans rp
  · exact a.trans ra
  · exact b.trans rd
  · exact c.trans rc
  · exact last.trans tail

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
