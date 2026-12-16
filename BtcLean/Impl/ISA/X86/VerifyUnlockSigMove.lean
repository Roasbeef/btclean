import BtcLean.Impl.ISA.X86.VerifyUnlockSigShift

/-!
  # The concrete zero-length shift

  The earlier bulk copy theorem requires at least two bytes.
  Here the insertion point equals the old end. The same responder
  handles a zero count and preserves every byte of memory.

  Checked claims:
  * The checked jump uses the resolved import and original arguments.
  * The aligned call has a valid link and two addresses in the inline
    object. Its concrete response satisfies the zero-length copy contract.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

/-- The empty move keeps both pointers in the inline object and
returns via the actual link with the SysV register guarantees. -/
structure EmptyShift (stub back : State) : Prop where
  /-- The resolved transfer preserves all state except the PC. -/
  path : CheckedTrace permissions stub { stub with pc := move }
  /-- The resolved library address is canonical. -/
  low : move.toNat < 2 ^ 47
  /-- The incoming stack has SysV alignment. -/
  aligned : (stub.regs 4).toNat % 16 = 8
  /-- The return address is readable. -/
  link : UserSpan permissions.readable (stub.regs 4) 8
  /-- The pushed link selects the instruction after the transfer. -/
  saved : readLE stub.mem (stub.regs 4) 8 = coreAMD64PrevectorInsertBase + 73
  /-- The exact return address is in canonical user space. -/
  canonical : (coreAMD64PrevectorInsertBase + 73).toNat < 2 ^ 47
  /-- The count is zero and both pointers are valid even for one byte. -/
  args : stub.regs 2 = 0 ∧ UserSpan permissions.readable (stub.regs 6) 1 ∧
    UserSpan permissions.writable (stub.regs 7) 1
  /-- The call respects the clear direction flag condition. -/
  incoming : stub.directionFlag = false
  /-- This is the concrete copy service at the resolved entry. -/
  reply : respond { stub with pc := move } = some back
  /-- The zero-count copy preserves all memory and returns RDI. -/
  moved : Memmove.Moved (fun _ => True) 0 { stub with pc := move } back
  /-- The exact memory is unchanged. -/
  mem : back.mem = stub.mem
  /-- The direction flag is clear after the service. -/
  direction : back.directionFlag = false

/-- The resolved concrete copy service leaves memory unchanged when
the measured byte count is zero. -/
theorem zeroCopy (call : State) (pc : call.pc = move) (len : call.regs 2 = 0) :
    respond call = some (copy call) ∧ Memmove.Moved (fun _ => True) 0 call (copy call) ∧
      (copy call).mem = call.mem ∧ (copy call).directionFlag = false := by
  have same : (copy call).mem = call.mem := by
    funext x
    simp [copy, len]
  refine ⟨?_, ⟨⟨rfl, rfl, rfl, (VerifyPairExample.resumed (fun _ => True) call _).2.2.2.1,
    ?_⟩, rfl, by intro i hi; omega⟩, same, (VerifyWitness.resume_direction call (call.regs 7)).1⟩
  · simp only [respond, pc]
    rfl
  · rw [same]
    exact fun _ _ => rfl

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The matched execution takes the actual stub to the concrete
service and returns with the input memory unchanged. -/
theorem SignatureInsert.emptyShift
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (path : CheckedTrace permissions z stub) (st : AtShift insertSP 0 z stub)
    (resolved : Memmove.Resolved permissions 0 move stub.mem) :
    ∃ back, EmptyShift stub back := by
  obtain ⟨image, ex, addr, value, low⟩ := resolved
  have jump := Memmove.arrives (r := stub.regs) (fs := stub.fsBase) (f := stub.flags)
    image ex addr value low
  rw [VectorFrame.zeroAdd, ← st.pc] at jump
  obtain ⟨dst, src, len⟩ := st.args
  have obj := h.called.args.1.trans h.start.path.args.1
  obtain ⟨reply, moved, same, df⟩ := zeroCopy { stub with pc := move } rfl len
  refine ⟨_, jump, low, ?_, ?_, ?_, by decide, ⟨len, ?_, ?_⟩,
    path.direction.trans h.direction, reply, moved, same, df⟩
  · rw [st.rsp]
    decide
  · rw [st.rsp]
    exact readable (by decide)
  · rw [st.rsp, st.mem, shifted, Scan.read_eight]
  · rw [src, obj]
    exact readable (by decide)
  · rw [dst, obj]
    exact writable (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
