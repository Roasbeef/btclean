import BtcLean.Impl.ISA.X86.VerifyUnlockSigTwo

/-!
  # Completing the one-byte signature length in the builder

  The helper returns to the +363 jump. Its frame and guard come
  from the second entered call. The measured operands and two-byte
  header survive the jump back to the common payload setup.

  Checked claims:
  * The second insertion retires a real RET to the selected link.
  * The resulting direct script is exactly the two-byte header.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The middle lengths execute the second insertion through its
checked return and jump to +90 with the measured complete header. -/
theorem SignatureMarker.medium
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (size : hash.length = 20) (lo : 75 < signature.length) (hi : signature.length ≤ 255) :
    ∃ y, BeforePayload signature array out y := by
  obtain ⟨x, site⟩ := h.second lo hi
  obtain ⟨stub, back, done, path, st, reply, run, pc, fs, heap, top, _⟩ := h.append size site
  obtain ⟨guard, link⟩ := site.links st
  have ex := h.start.arguments.2.1
  have code := Eval.preserve path (h.source.insertCode size) ex
  have builder := Eval.preserve path h.image h.start.start.exec
  rw [← reply.mem] at code builder
  have ret := Eval.InlineInsert.finish (fs := done.fsBase) (f := done.flags)
    (Eval.preserve run code ex) ex top (readable (by decide))
    (by rw [fs]; exact readable (by decide))
    (by rw [fs, heap]; exact guard) (by rw [heap, link]; decide)
  rw [← pc] at ret
  obtain ⟨before, mid, steps, decoded, jump, target, mem, tls, rsp, bx, bp, _⟩ :=
    Returns.prepend run ret
  have trace : CheckedTrace permissions back mid := steps.tail jump
  rw [heap] at target mem bx bp
  have here := target.trans link
  obtain ⟨_, y, branch, next, seg, state, same⟩ :=
    secondJump (r := mid.regs) (f := mid.flags) (fs := mid.fsBase)
      (Eval.preserve trace builder h.start.start.exec) h.start.start.exec
  rw [← here] at branch
  have last : CheckedTrace permissions mid y := branch
  obtain ⟨_, rb, rp, _⟩ := secondField_saved x
  refine ⟨y, ?_, next, seg.trans (tls.trans fs), ?_, ?_, ?_, ?_,
    last.direction.trans (trace.direction.trans reply.direction)⟩
  · rw [HeaderPath, ite_eq_right (by omega), ite_eq_left hi]
    exact ⟨stub, back, mid, path, reply, ⟨before, mid, steps, decoded, jump, rfl⟩, here, last⟩
  · rw [same]
    exact rsp
  · rw [same, bx, bp, rb, rp]
    exact site.args
  · rw [state, mem]
    exact site.frame st
  rw [state, mem]
  exact h.mediumBytes site st lo hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
