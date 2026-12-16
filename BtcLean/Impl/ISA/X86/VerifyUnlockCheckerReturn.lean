import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerScope

/-!
  # Returning false to EvalChecksig for a malformed key

  Only the observed tag and length are needed. The rejecting branch
  reads the saved guard and callee-save slots before consuming the
  link supplied by the loaded virtual method call.

  Checked claims:
  * An invalid key shape returns zero at +716 in EvalChecksig.
  * The restored frame, saved success byte and live script retain
    their caller values.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The ECDSA method has returned the indicated Boolean along the measured key path. -/
structure KeyReturned (hash signature key : List UInt8) (ptr address array : Word)
    (v u entry back : State) (copy : CheckerCopy := none) (ok : Bool := false)
    (deep : Bool := false) : Prop where
  /-- The virtual call on the original two input vectors is on this path. -/
  start : AtChecker hash signature key ptr address array v u entry
  /-- The early branch returns from the shape test. The copying
  branch records the intervening calls in its explicit relation. -/
  path : copy.getD (fun x y => ∃ t,
    KeyChecked hash signature key ptr address array x t ∧ Returns permissions t (· = y)) entry back
  /-- The link belongs to the reached CALL and RAX contains the result. -/
  result : back.pc = coreAMD64EvalCheckSigBase + 716 ∧ back.regs 0 = if ok then 1 else 0
  /-- The early path only saves registers and TLS. A copy has a larger scratch area. -/
  mem : CheckerChanges copy entry back.mem deep
  /-- The helper's stack, TLS and direction are restored. -/
  frame : back.regs 4 = helperSP ∧ back.fsBase = 0x6000 ∧ back.directionFlag = false
  /-- All six saved registers resume at their incoming values. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → back.regs j = entry.regs j
  /-- The encoding result is still in the caller's local spill. -/
  success : readLE back.mem (helperSP + 8) 1 = 1
  /-- Both vectors and the active script survive the return. -/
  memory : CheckerData hash signature key array ptr address back.mem deep

/-- For a tag and size inconsistency the linked checker restores
its caller and returns false before accessing transaction fields. -/
theorem KeyChecked.rejected
    (h : KeyChecked hash signature key ptr address array entry t)
    (start : AtChecker hash signature key ptr address array v u entry)
    (bad : ¬ Spend.HasKeyShape key) (size : hash.length = 20) :
    ∃ back, KeyReturned hash signature key ptr address array v u entry back := by
  obtain ⟨_, _, call⟩ := start.path
  have pc := h.reject bad
  have code := (h.memory.source.checker size).2.2.2
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, z, path, next, tls, mem, zero, bp⟩ :=
    Eval.Checker.failure (f := t.flags) (r := t.regs) (fs := t.fsBase) code ex
  rw [← pc] at path
  have trace : CheckedTrace permissions t z := path
  have same := mem.trans h.mem
  have seg := tls.trans h.frame.2.2
  obtain ⟨link, one, guard⟩ := call.savedWords
  rw [← same] at link one guard
  obtain ⟨before, back, steps, decoded, ret, site, frame, fs, rsp, value, bx, a, b, c, d, fp, _⟩ :=
    Eval.Checker.finish (fs := z.fsBase) (f := z.flags) (Eval.preserve trace code ex) ex
      (bp.trans h.frame.1) (readable (by decide))
      (by rw [seg]; exact readable (by decide)) (by rw [seg]; exact guard)
      (by rw [link]; decide)
  rw [← next] at steps
  have through : CheckedTrace permissions t back := trace.trans (steps.tail ret)
  obtain ⟨_, loaded, tail⟩ := h.path
  have all : CheckedTrace permissions entry back := loaded.path.trans (tail.trans through)
  refine ⟨back, start, ⟨t, h, before, back, trace.trans steps, decoded, ret, rfl⟩,
    ⟨site.trans link, value.trans zero⟩, frame.trans same,
    ⟨rsp, fs.trans seg, all.direction.trans call.frame.2.2⟩, ?_, by rw [frame]; exact one,
    (frame.trans mem).symm ▸ h.memory⟩
  obtain ⟨r3, r12, r13, r14, r15, r5⟩ := checkerSaved entry
  rw [← same] at r3 r12 r13 r14 r15 r5
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx.trans r3
  · exact fp.trans r5
  · exact a.trans r12
  · exact b.trans r13
  · exact c.trans r14
  · exact d.trans r15

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
