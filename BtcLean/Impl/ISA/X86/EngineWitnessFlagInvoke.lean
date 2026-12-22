import BtcLean.Impl.ISA.X86.EngineWitnessFlagRequest

/-!
  # The x86-64 handler resumes after the digest allocation

  The request contains the typed descriptor and the caller's
  actual return address. The ordinary newobject response resumes
  the linked handler with a zeroed twenty-byte result object.

  Checked claims:
  * The pinned element and array types authorize the modeled reply.
  * The checked call to Hash160 uses the original key slice.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead readLE_store64)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window priorSpan)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s t v w : State}

private theorem reply (req : AtRequest sig signature key v w)
    (before : Core.Heap.Preserved live old 296 m w.mem)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ back, DigestReply w back := by
  have types := DigestLayout.typesIn ok
  have array := types.1.after before
  have byte := types.2.after before
  have typ := DigestInfo.amd64 array.1 byte.1
  have arg : w.regs 0 = btcdAMD64DigestTypeBase := req.arg
  refine ⟨resume w (window 4) (zeroDigest w.mem), ?_, ?_, ?_, ?_, ?_,
    digestResumes w, ?_, rfl, rfl⟩
  · rw [arg]
    exact typ
  · rw [arg]
    exact array.2.1
  · exact byte.2.1
  · rw [req.top]
    exact readable (by decide)
  · apply ite_eq_left
    exact ⟨req.pc, by rw [req.top, (req.saved frameApart).1], arg, by rw [arg, typ.size]⟩
  · rw [req.top]
    exact digestSpace

/-- The reached allocator request has a typed reply whose continuation
enters the linked hash routine with the original slice in its registers. -/
theorem Dispatched.invokeHash (path : Dispatched m sig hash signature key s t v)
    (req : AtRequest sig signature key v w)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash))) :
    ∃ y, DigestCall sig signature key w y := by
  have before := AtRequest.keeps req path.kept
  obtain ⟨back, answer⟩ := reply req before ok
  obtain ⟨_, _, _, _, _, _, call⟩ := path.call
  have image := (DigestLayout.codeIn (a := btcdAMD64OpcodeHash160Base)
    (bytes := btcdAMD64OpcodeHash160) ok 31 rfl (by decide +kernel)).after before
  obtain ⟨pc, stack, base, thread, tls, lo, hi, keeps⟩ := answer.abi
  obtain ⟨link, len, cap, ptr, _⟩ := req.saved frameApart
  rw [req.top, link] at pc
  rw [req.top, BitVec.add_assoc] at stack
  have text := keeps.mapped (priorSpan (by decide +kernel)) image.1
  obtain ⟨_, y, trace, dest, top, bp, g, fs, low, high, src, size, room, mem⟩ :=
    Execute.invokeHash (r := back.regs) (f := back.flags) (fs := back.fsBase) (sp := hashFrame)
      text image.2.1 (writable (by decide) (by decide)) (readable (by decide)) stack
      ((keeps.read (priorSpan (by decide))).trans ptr)
      ((keeps.read (priorSpan (by decide))).trans len)
      ((keeps.read (priorSpan (by decide))).trans cap)
  rw [← pc] at trace
  rw [answer.pointer, answer.written] at mem
  refine ⟨y, ⟨back, answer, trace⟩, dest, top, bp.trans (base.trans req.base),
    ⟨g.trans (thread.trans (req.thread.trans call.thread.1)),
      fs.trans (tls.trans (req.tls.trans call.thread.2))⟩,
    ⟨low.trans (lo.trans (req.lo.trans call.zero.1)),
      high.trans (hi.trans (req.hi.trans call.zero.2))⟩, src, size, room, ?_, ?_, mem⟩
  · rw [mem, top, hashInvoke, readLE_store64]
  · simp (disch := decide) only [mem, hashInvoke, DisjointRead.read_field, readLE_store64]

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
