import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerOutput

/-!
  # Returning from EvalChecksig with the original signature result

  The original caller and guard survive the entire deletion,
  encoding and checker path. The helper consumes its own +13704
  link with a true execution status and the signature result byte.

  Checked claims:
  * The checked RET restores the actual interpreter stack and registers.
  * The two input payloads, caller frame and text survive the result store.
  * Every other interpreter local outside the end spill is retained.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- EvalChecksig has completed normally and stored its Boolean
on the same matched-key path. The interpreter still owns both inputs. -/
structure CheckerExit (hash signature key : List UInt8) (ptr address array : Word)
    (v u done : State) (copy : CheckerCopy := none) (ok : Bool := false)
    (deep : Bool := false) : Prop where
  /-- The method result leads to the actual helper RET. -/
  path : ∃ entry back,
    KeyReturned hash signature key ptr address array v u entry back copy ok deep ∧
    Returns permissions back (· = done)
  /-- The saved registers and frame reads agree with the real caller. -/
  preserved : ∃ target s, BoundSigCall hash signature key array ptr address v u target s ∧
    CheckerReadsAfter copy target.mem done.mem deep ∧
    ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → done.regs j = s.regs j
  /-- The helper returned through the link pushed by the opcode. -/
  pc : done.pc = coreAMD64EvalScriptBase + 13704
  /-- The helper reports success and the output byte holds the result. -/
  result : done.regs 0 = 1 ∧ readLE done.mem (sp + 178) 1 = (if ok then 1 else 0)
  /-- The caller still needs to discard its four stack arguments. -/
  frame : done.regs 4 = sp - 32 ∧ done.fsBase = 0x6000 ∧ done.directionFlag = false ∧
    done.regs 5 = sp + 1840 ∧ done.regs 12 = registers 6
  /-- The caller retains its live input vectors. -/
  stack : MainStack permissions live done.mem sp array 4 [(ptr, signature), (address, key)]
  /-- Both original return frames remain available. -/
  caller : Caller done.mem
  /-- The linked text and external data are still loaded. -/
  source : Source hash done.mem deep

/-- The checked helper restores its six caller registers and returns
one in EAX with the Boolean in the original signature result slot. -/
theorem KeyReturned.leave {ok : Bool}
    (h : KeyReturned hash signature key ptr address array v u entry back copy ok deep)
    (size : hash.length = 20) :
    ∃ done, CheckerExit hash signature key ptr address array v u done copy ok deep := by
  obtain ⟨target, s, old, saved, caller, guard, link, reads⟩ := h.caller
  obtain ⟨t, trace, pc, mem, tls, top, one⟩ := h.output size
  obtain ⟨restored, same, pushed⟩ := checkerOutputSaved saved guard link ok
  obtain ⟨code, outer, stored, zero⟩ := h.memory.output caller ok
  rw [← mem] at restored same pushed code outer stored zero
  have ex : UserSpan permissions.executable coreAMD64EvalCheckSigBase
      coreAMD64EvalCheckSig.size := executable (by decide) (by decide +kernel)
  obtain ⟨before, done, steps, decoded, ret, next, keep, seg, rsp, ax, bx, bp, a, b, c, d, _⟩ :=
    Eval.Checker.leave (f := t.flags) (fs := t.fsBase) (code.checkSigCode size) ex top
      (readable (by decide)) (by rw [tls]; exact readable (by decide))
      (by rw [tls]; exact same) (by rw [pushed]; decide)
  rw [← pc] at steps
  have suffixPath : CheckedTrace permissions t done := steps.tail ret
  have kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → done.regs j = s.regs j := by
    obtain ⟨r3, r5, r12, r13, r14, r15⟩ := restored
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bx.trans r3
    · exact bp.trans r5
    · exact a.trans r12
    · exact b.trans r13
    · exact c.trans r14
    · exact d.trans r15
  refine ⟨done, ⟨entry, back, h, before, done, trace.trans steps, decoded, ret, rfl⟩,
    ⟨target, s, old, ?_, kept⟩, next.trans pushed, ⟨ax.trans one, by rw [keep]; exact zero⟩,
    ⟨rsp, seg.trans tls, suffixPath.direction.trans (trace.direction.trans h.frame.2.2),
      (kept 5 (by decide)).trans old.frame.1, (kept 12 (by decide)).trans old.frame.2⟩,
    keep.symm ▸ stored, keep.symm ▸ outer, keep.symm ▸ code⟩
  rw [keep, mem]
  exact reads.output ok

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
