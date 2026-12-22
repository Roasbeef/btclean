import BtcLean.Impl.ISA.X86.VerifySavedPairMethodEval
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedRoute

/-!
  # Testing the empty item after key shape rejection

  The shape test precedes the transaction digest. The linked
  interpreter still succeeds and pushes an empty item.

  Checked claims:
  * The verifier reaches the false branch without reading a null pointer.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp)

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u t : State} [supplied : Core.CallerMemory (BitVec 64)]

/-- A key whose length does not match its tag leaves a null header.
The top scan reads both cursors and reaches the EVAL_FALSE branch. -/
theorem FalseResult.test
    (h : FalseResult flags hash signature key ptr address array origin target u t)
    (size : hash.length = 20) :
    CheckedArrives permissions t
      (TopChoice coreAMD64VerifyScriptBase sp 0x6000 (registers 9) array
        (array + 24) t.mem false) := by
  obtain ⟨code, ex, _⟩ := truthPrefix (h.source.verdict size) (held (by decide +kernel))
  obtain ⟨_, _, top, bp, status, _⟩ := h.caller.caller.1
  obtain ⟨rsp, _, rbp, _, _, _, errReg⟩ := h.restored
  rw [top, BitVec.add_assoc] at rsp
  have eq : (⟨coreAMD64VerifyScriptBase + 523, t.regs, t.flags, t.mem, 0x6000⟩ : State) = t :=
    by rw [← h.pc, ← h.tls]
  have last := h.head.2.1
  rw [BitVec.add_assoc] at last
  have pos : array + 24 + -24 = array := by
    rw [BitVec.add_assoc, show (24 : Word) + -24 = 0#64 by decide, BitVec.add_zero]
  have next : array + 24 + -16 = array + 8 := by rw [BitVec.add_assoc]; rfl
  have view : Core.ScriptRange t.mem 0 0 [] := ⟨by decide, by decide, by simp⟩
  have read : UserSpan permissions.readable 0 0 := ⟨by decide, fun i hi => by omega⟩
  have element : UserSpan permissions.readable array 96 := h.slots.1.2.1
  rw [← eq]
  refine topItem code (readable (by decide)) (writable (by decide) (by decide))
    rsp (rbp.trans bp) (errReg.trans status) h.yes h.head.1 last ?_ ?_ ?_
    (by rw [pos]; exact h.item.1) (by rw [next]; exact h.item.2.1) view read ex
  · intro same
    have eq := congrArg (· - array) same
    rw [BitVec.sub_self, BitVec.add_comm array, BitVec.add_sub_cancel] at eq
    exact absurd eq (by decide)
  · rw [pos]
    simpa using element.field 0 8 (by decide)
  · rw [next]
    exact element.field 8 8 (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
