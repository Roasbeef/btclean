import BtcLean.Impl.ISA.RV64.VerifyKeyHashDigest
import BtcLean.Impl.ISA.RV64.VerifyVectorHandler

/-!
  # Requesting a digest buffer for a stack with null entries

  Checked claims:
  * The linked handler requests a fresh twenty-byte buffer with the same checked return link.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Verify
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live readable writable)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (protect)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back : State} {start : State → Prop}

/-- Starting at the supplied handler state, the measured allocation
resumes at +1714 with the same three live entries and a fresh 20-byte buffer. -/
theorem VectorInput.acquire (h : VectorInput hash signature key ptr address array fresh t)
    (before : start t)
    (space : Core.Heap.Fresh (protect live
      [(ptr, signature), (address, key), (fresh, key)] array 4)
        permissions.readable permissions.writable 0 0 (reader 20) 20) :
    ∃ call out, BufferAt sig hash signature key ptr address array fresh t call out start := by
  obtain ⟨pc, arg, _, _, _, code, exec, opcode, lib, ⟨r, saved, dst, state, exit, items⟩, _⟩ := h
  have header := items.header
  rw [dst] at header
  have top := state.1.1
  have stack := state.1.2.2.2.1.trans dst
  obtain ⟨call, path, target, link, length, slot, len, count, held, mem⟩ :=
    Eval.Hash.request (r := t.regs) (array := array) exit.image exit.exec
      (by rw [top]; exact writable (by decide) (by decide)) (top.symm ▸ exit.aligned)
      (by rw [stack]; exact readable (by decide)) (by rw [stack]; decide)
      (by rw [stack]; exact header.1) (by rw [stack]; exact header.2.1) arg
  rw [← pc] at path
  rw [top] at mem
  let keep := protect live [(ptr, signature), (address, key), (fresh, key)] array 4
  have back := VerifyPairExample.allocated keep call (reader 20)
  have framed : Scan.Framed t.mem call.mem (child sp + 816) 24 := by
    rw [mem]
    exact StackCopy.clearHeader_frame _ _
  refine ⟨call, allocate call (reader 20),
    before, path, target, ?_, ?_, length, link,
    VerifySequencePool.hashReply target link length, back, link,
    (held 2 (by decide)).trans top, rfl, slot, len, count, held.resume back, space,
    mem, ?_, framed, (framed _ _ (VerifyWitness.away (by decide))).trans opcode,
    afterTrace (t := call) lib path, path.mapped exit.image exit.exec.2, exit.exec⟩
  · rw [target]
    exact path.mapped code exec.2
  · rw [target]
    exact exec
  · change Core.Output.Header call.mem _ _ _ _
    rw [mem]
    simp (disch := decide) only [StackCopy.clearHeader, Core.Output.Header,
      BitVec.add_assoc, BitVec.reduceAdd, store64, DisjointRead.read_field,
      Scan.read_eight, and_true]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
