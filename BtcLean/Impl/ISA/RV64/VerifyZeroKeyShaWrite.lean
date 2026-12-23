import BtcLean.Impl.ISA.RV64.VerifyVectorControl

/-!
  # Passing a null vector to SHA-256 Write on RV64

  Checked claims:
  * The constructor returns to a Write call with no input bytes.
  * The existing Write response leaves the empty message buffered.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable)
open Tokenizer (word)

open VerifySequenceFixture (live kept)
open Core.SequencePool (reader)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual Write arguments, loaded code and retained data
at the call following the constructor. -/
structure EmptyWriting (sig hash signature key : List UInt8) (ptr address array fresh : Word)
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
  /-- The source is the null vector itself. -/
  input : fresh = 0 ∧ key = []
  /-- No byte from the receiver is used as input. -/
  span : Span permissions.readable fresh key.length ∧ DisjointRead receiver 104 fresh key.length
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
theorem VectorConstructorAt.writeEmpty
    (before : VectorConstructorAt sig hash signature key ptr address array fresh
    t call out back u v start) (empty : key = []) (null : fresh = 0) :
    ∃ x, EmptyWriting sig hash signature key ptr address array fresh x start := by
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
    ⟨null, empty⟩, ?_, unchanged.symm ▸ third,
    ⟨r, dst, unchanged.symm ▸ active⟩, ?_, trace.mapped image exec.2, exec, helpers.after trace⟩
  · rw [empty, null]
    exact ⟨⟨by decide, by simp⟩, away (by decide)⟩
  rw [unchanged, mem]
  apply header.after
  intro i hi
  have gap : DisjointRead receiver 104 (child sp + 816) 24 := away (by decide)
  have callee : DisjointRead (child sp + -32) 32 (child sp + 816) 24 := away (by decide)
  exact constructed_read _ (callee.field i 8 hi) (gap.field i 8 hi)

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x y : State}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- With any callee scratch, Write produces exactly the buffered
key and leaves the digest vector and interpreter text intact. -/
theorem EmptyWriting.buffer
    (entry : EmptyWriting sig hash signature key ptr address array fresh x start)
    (scratch : Memory) :
    let y := afterWrite scratch x
    Core.Sha.Buffered y.mem receiver key ∧
    Core.Output.Header y.mem (child sp + 816) (reader 20) (reader 20 + 20) (reader 20 + 20) ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript y.mem ∧ HashText y.mem := by
  have frame := writeFrame entry.context scratch
  refine ⟨?_, entry.result.after ?_, framedText frame entry.image entry.exec,
    entry.helpers.framed frame⟩
  · have bound : key.length < 2 ^ 64 := by rw [entry.input.2]; decide
    have write := Core.Sha.written entry.initial entry.length bound entry.item.2
    simp only [afterWrite, returned, entry.context, entry.data]
    exact write.after (scratchFrame _ _) (away (by decide))
  intro i hi
  have low : DisjointRead 0x7000 scratchSize (child sp + 816) 24 := away (by decide)
  have high : DisjointRead receiver 104 (child sp + 816) 24 := away (by decide)
  exact writeRead entry.context scratch (low.field i 8 hi) (high.field i 8 hi)

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
