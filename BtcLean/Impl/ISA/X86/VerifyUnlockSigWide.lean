import BtcLean.Impl.ISA.X86.VerifyUnlockSigLengths

/-!
  # Completing OP_PUSHDATA2 from the reached vector

  Lengths from 256 through 520 cause a direct +429 to +677 transfer.
  At the return the original end is still R12 and the full difference
  of the signature bounds is still R13.

  Checked claims:
  * The matched run reaches the actual two-byte length store.
  * The builder reaches its common payload site with a three-byte header.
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

/-- The long branch uses the original vector and completes the
two-byte length field by one checked transfer and a word store. -/
theorem SignatureMarker.wide
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (size : hash.length = 20) (wide : 255 < signature.length) (bound : signature.length ≤ 520) :
    ∃ y, BeforePayload signature array out y := by
  have pc : out.pc = coreAMD64BuildSignatureScriptBase + 429 := by
    rw [h.returned.pc, continuation, ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨slot, begin, last, count, fs⟩ := h.bounds
  have ex := h.start.start.exec
  obtain ⟨_, stub, steps, target, tls, mem, top, obj, arr, ptr, len, dest, src, zero⟩ :=
    wideCall (f := out.flags) (fs := out.fsBase) (script := pushObject) h.image ex
      h.returned.top h.args.1 h.args.2 slot begin last count (readable (by decide))
      (writable (by decide) (by decide))
  rw [← pc] at steps
  have path : CheckedTrace permissions out stub := steps
  have saved : readLE stub.mem (builderSP - 8) 8 = coreAMD64BuildSignatureScriptBase + 677 := by
    rw [mem, Scan.read_eight]
  obtain ⟨back, reply⟩ := h.shift size path target top (by decide) (readable (by decide))
    saved (by decide) src dest (readable (by decide)) (writable (by decide) (by decide)) zero
  have code := Eval.preserve path h.image ex
  rw [← reply.mem] at code
  have valid : readLE back.mem (pushObject + 28) 4 = 1 := by
    rw [reply.mem, mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact count
  obtain ⟨resume, rsp, seg, kept⟩ := reply.resumed
  obtain ⟨_, y, run, next, tls', mem', stack, dst, ref⟩ :=
    wideStore (f := back.flags) (fs := back.fsBase) code ex ((kept 3 (by decide)).trans obj)
      ((kept 12 (by decide)).trans ptr) ((kept 13 (by decide)).trans len)
      valid (readable (by decide)) (writable (by decide) (by decide))
  rw [← resume] at run
  have trace : CheckedTrace permissions back y := run
  have writes : y.mem = wideLength out.mem signature.length := by
    rw [mem', reply.mem, mem]
    rfl
  refine ⟨y, ?_, next, tls'.trans (seg.trans (tls.trans fs)), stack.trans rsp,
    ⟨dst, ref.trans ((kept 5 (by decide)).trans arr)⟩, ?_, ?_,
    trace.direction.trans reply.direction⟩
  · rw [HeaderPath, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨stub, back, path, reply, trace⟩
  · rw [writes]
    exact wideLength_frame _ _
  rw [writes]
  exact h.wideBytes wide bound

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
