import BtcLean.Impl.ISA.X86.VerifyNullEncodingGate
import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingReturn

/-!
  # A successful x86-64 encoding return for OP_0

  Checked claims:
  * Core checks its saved guard and link on the empty branch.
  * EAX holds one at offset 662 and the key slot register is unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The empty-signature check returns one to the instruction after
the actual CALL. No result byte or Script error has been written. -/
structure NullSignaturePassed (flags : Script.Flags) (array : Word) (s t : State) : Prop where
  /-- The callee received the flag argument, first slot and status pointer. -/
  path : ∃ u, EncodingInvocation flags coreAMD64CheckSignatureEncodingBase
    (coreAMD64EvalCheckSigBase + 662) array s u ∧ u.regs 2 = registers 9 ∧
    Returns permissions u (· = t)
  /-- The checked trace follows the CALL through RET. -/
  trace : CheckedTrace permissions s t
  /-- Control is back at the result test. -/
  pc : t.pc = coreAMD64EvalCheckSigBase + 662
  /-- Empty is a valid encoding regardless of DERSIG. -/
  ok : t.regs 0 = 1
  /-- The caller's thread, stack pointer and direction are restored. -/
  frame : t.regs 4 = helperSP ∧ t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- Writes stay in the helper's own frame. -/
  reads : Scan.Framed s.mem t.mem findSP 192
  /-- All six saved registers are restored. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = s.regs j

/-- Both settings of DERSIG give the same successful return for
the original null slot. The actual status address survives the call. -/
theorem NullEncodingReady.passed
    (h : NullEncodingReady flags hash key array last out first) (size : hash.length = 20) :
    ∃ signed, NullSignaturePassed flags array first signed := by
  obtain ⟨sigEntry, middle, call, status, steps, pc, mem, top, fs⟩ := h.gate size
  have code := Eval.preserve call.trace (h.source.encoding size).1
    (executable (by decide) (by decide +kernel))
  have reads : Scan.Framed first.mem middle.mem findSP 192 := by
    rw [mem, signatureSaves]
    exact Scan.Framed.write (by decide) call.saves
  have link : readLE middle.mem (findSP + 184) 8 = coreAMD64EvalCheckSigBase + 662 := by
    simp (disch := first | apply separate <;> decide | fail) only
      [mem, signatureSaves, Eval.CheckSig.prologue, DisjointRead.read_store]
    rw [call.mem]
    exact Scan.read_eight _ _ _
  have canary : readLE middle.mem (findSP + 120#64) 8 = readLE middle.mem
      (middle.fsBase + 40) 8 := by
    rw [fs, reads (0x6000 + 40) 8 (separate (by decide) (by decide) (by decide)), mem,
      signatureSaves]
    exact Scan.read_eight _ _ _
  have ex : UserSpan permissions.executable coreAMD64CheckSignatureEncodingBase
      coreAMD64CheckSignatureEncoding.size := executable (by decide) (by decide +kernel)
  obtain ⟨before, signed, path, decoded, ret, target, same, seg, rsp, ax, bx, bp,
    a, b, c, d, _⟩ := Eval.Encoding.signatureReturn (f := middle.flags)
      (Eval.preserve steps code ex) ex top
      (readable (by decide)) (by rw [fs]; exact readable (by decide)) canary
      (by rw [link]; decide)
  rw [← pc] at path
  have trace : CheckedTrace permissions middle signed := path.tail ret
  refine ⟨signed, ⟨sigEntry, call, status, before, signed, steps.trans path, decoded, ret, rfl⟩,
    call.trace.trans (steps.trans trace), target.trans link, ax,
    ⟨rsp, seg.trans fs, trace.direction.trans (steps.direction.trans call.frame.2.2)⟩,
    by rw [same]; exact reads, ?_⟩
  simp (disch := first | apply separate <;> decide | fail) only
    [mem, signatureSaves, Eval.CheckSig.prologue, DisjointRead.read_store, Scan.read_eight]
    at bx bp a b c d
  intro j hj
  refine Eq.trans ?_ (call.saved j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
