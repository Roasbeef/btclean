import BtcLean.Impl.ISA.RV64.VerifyKeyHashWrite
import BtcLean.Impl.ISA.RV64.VerifyVectorShaCall

/-!
  # Writing the duplicate key with optional stack buffers

  Checked claims:
  * The caller requests exactly the bytes of the nonempty key, preserving all three slots.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable)
open Tokenizer (word)

set_option maxRecDepth 65536

open VerifySequenceFixture (live kept)
open Core.SequencePool (reader)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual Write arguments, loaded code and retained data
at the call following the constructor. -/
structure VectorWriting (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (x : State)
    (start : State → Prop) : Prop where
  /-- The constructor and the call to Write occur on the same path. -/
  prior : ∃ t call out back u v w,
    VectorConstructorAt sig hash signature key ptr address array fresh t call out back u v start ∧
    Initialized v w ∧ CheckedTrace permissions w x ∧ x.mem = w.mem ∧
    (∀ j, j ∉ [1, 10, 11, 12] → x.regs j = w.regs j)
  /-- The call reaches the linked method. -/
  target : x.pc = coreRV64Sha256WriteBase
  /-- The link returns to the capacity check. -/
  link : x.regs 1 = coreRV64EvalScriptBase + 13016
  /-- The caller still uses the interpreter stack. -/
  top : x.regs 2 = child sp
  /-- The receiver is saved in x8. -/
  saved : x.regs 8 = receiver
  /-- The first argument addresses the receiver. -/
  context : x.regs 10 = receiver
  /-- The second argument points to the key copy. -/
  data : x.regs 11 = fresh
  /-- The third argument is the key length in bytes. -/
  length : x.regs 12 = word key.length
  /-- The constructor established the initial SHA-256 state. -/
  initial : Core.Sha.Initial x.mem receiver
  /-- The whole receiver is readable. -/
  read : Span permissions.readable receiver 104
  /-- The whole receiver is writable. -/
  write : Span permissions.writable receiver 104
  /-- The key bytes are readable in a disjoint allocation. -/
  input : Core.Heap.Fresh live permissions.readable permissions.writable 0 0 fresh key.length
  /-- The top stack slot contains the exact supplied key. -/
  item : Core.Output.Holds x.mem (array + 48) fresh (fresh + word key.length) key
  /-- All three occupied slots and their payloads remain live. -/
  stack : ∃ r, r 10 = sp + 56 ∧ Eval.Payload.Sequence.Incoming permissions live x.mem r
    [(ptr, signature), (address, key), (fresh, key)] array 4
  /-- The output range still spans exactly twenty bytes. -/
  result : Core.Output.Header x.mem (child sp + 816) (reader 20) (reader 20 + 20) (reader 20 + 20)
  /-- The interpreter bytes are ready for the return. -/
  image : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript x.mem
  /-- The interpreter is executable. -/
  exec : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size
  /-- All six crypto symbols remain loaded and executable. -/
  helpers : HashText x.mem

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back u v : State} {start : State → Prop}

/-- The constructor returns to the actual script and the interpreter
passes the top key to the linked Write method. -/
theorem VectorConstructorAt.write
    (before : VectorConstructorAt sig hash signature key ptr address array fresh
    t call out back u v start) (pos : 0 < key.length) :
    ∃ x, VectorWriting sig hash signature key ptr address array fresh x start := by
  have path := before
  obtain ⟨ready, ctor, slot, cell, value, _, _, _, header, _, _, r, dst, stack⟩ := before
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, exec⟩, _⟩ := ready
  obtain ⟨w, returned⟩ := ctor.initialize cell value exec
  have run := returned
  obtain ⟨_, pc, top, saved, keyPtr, _, mem, initial, image, helpers⟩ := returned
  have frame : Scan.Framed v.mem w.mem (child sp + -32) 1488 := by
    rw [mem]
    exact constructed_frame _
  have active := stack.afterFrame frame (kept (by decide)) (by rw [dst]; exact away (by decide))
  have third := active.contents.1.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at third
  obtain ⟨x, trace, target, link, ctx, data, length, same, unchanged⟩ :=
    writeLink image exec saved (keyPtr.trans slot) active.contents.2.2 third
  rw [← pc] at trace
  refine ⟨x, ⟨t, call, out, back, u, v, w, path, run,
    trace, unchanged, same⟩, target, link, (same 2 (by decide)).trans top,
    (same 8 (by decide)).trans saved, ctx, data, length, unchanged.symm ▸ initial,
    readable (by decide), writable (by decide) (by decide),
    active.contents.2.1.fresh (by simp) pos, unchanged.symm ▸ third,
    ⟨r, dst, unchanged.symm ▸ active⟩, ?_, trace.mapped image exec.2, exec, helpers.after trace⟩
  rw [unchanged, mem]
  apply header.after
  intro i hi
  have gap : DisjointRead receiver 104 (child sp + 816) 24 := away (by decide)
  have callee : DisjointRead (child sp + -32) 32 (child sp + 816) 24 := away (by decide)
  exact constructed_read _ (callee.field i 8 hi) (gap.field i 8 hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
