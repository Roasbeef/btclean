import BtcLean.Impl.ISA.X86.VerifyUnlockEqualLoop

/-!
  # The linked x86-64 reader for OP_EQUALVERIFY

  The interpreter passes its existing vector with 20 bytes of room.
  A one-byte opcode clears the payload length. It cannot request
  another allocation.

  Checked claims:
  * The CALL uses the post-push cursor and buffer bounds.
  * GetScriptOp returns through +533 with opcode 136 and an
    empty vector of unchanged capacity, leaving OP_CHECKSIG.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader call receives the original lock script's two-byte
suffix and the entire existing vector. -/
theorem EqualLoop.invoke (h : EqualLoop hash array items checked next)
    (size : hash.length = 20) :
    CheckedArrives permissions next (fun start =>
      SecondCall coreAMD64EvalScriptBase sp 0x6000 (data + 23) (data + 25)
        (reader 20) 20 [136, 172] next start) := by
  have path := h.path
  have frame := path.frame
  obtain ⟨last, rd, _⟩ := frame.source.inputs (off := 23) (n := 2) size (by decide) (by decide)
  have code := region_mapped frame.image 0 2048
  have ex := region_span (executable (a := coreAMD64EvalScriptBase)
    (n := coreAMD64EvalScript.size) (by decide) (by decide +kernel))
    (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have run := Eval.Reader.enterWith (f := next.flags) (op := 136) (tail := [172]) code
    (readable (by decide)) path.regs.1 path.regs.2.1 frame.refs
    (by rw [path.regs.2.2]; exact last) (by rw [path.regs.2.2]; exact readable (by decide))
    (by rw [path.regs.2.2]; exact readable (by decide)) ex rd h.rest path.iter h.header
  obtain ⟨valid, regs, flags, trace, child, stop, it, dst, vec, saved, script, area,
      entry, link, clear, hdr, writes⟩ := run
  rw [← path.pc, ← path.tls] at trace
  exact ⟨by rw [path.pc]; exact valid, _, trace, ⟨rfl, child, it, stop, dst, vec,
    rfl, path.tls, saved.trans path.regs.2.1.symm, script⟩, area, entry, link, clear, hdr, writes⟩

/-- The reached call and its checked RET leave a zero-length
payload in the original buffer and the opcode at the expected slot. -/
def EqualRead (array : Word) (items : Items) (next entry : State) : Prop :=
  let keep := occupied live array 4 items
  Returns permissions next (· = entry) ∧ entry.pc = coreAMD64EvalScriptBase + 533 ∧
  entry.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) entry.regs ∧
  ReadKeeps keep low sp next.mem entry.mem ∧ entry.regs 0 = 1 ∧
  readLE entry.mem (sp + 180#64) 4 = 136 ∧ readLE entry.mem (sp + 184#64) 8 = data + 24 ∧
  Core.Output.Holds entry.mem (sp + 288#64) (reader 20) (reader 20 + 20) []

/-- The same reader call returns opcode 136 without invoking the
allocator, advancing the interpreter cursor by exactly one byte. -/
theorem EqualLoop.read (h : EqualLoop hash array items checked next)
    (size : hash.length = 20) :
    ∃ entry, EqualRead array items next entry := by
  obtain ⟨_, start, via, args⟩ := h.invoke size
  obtain ⟨_, rd, r, env⟩ := h.path.frame.source.inputs (off := 23) (n := 2) size
    (by decide) (by decide)
  let rs := fun i => if i = 6 then registers 6 else r i
  have inputs : Eval.Payload.Inputs permissions live next.mem rs coreAMD64EvalScriptBase sp low
      0x6000 (registers 9) 0xc0ffee (data + 23) 2 :=
    ⟨env.reserved, env.copy, env.script, env.readable, env.reader, env.release⟩
  have parse : Script.Token.read 136 [172] = some (⟨136, []⟩, [172]) := by decide +kernel
  obtain ⟨dest, entry, ⟨before, route, dec, step⟩, pc, tls, regs, keep, ok, opcode, iter, _,
      vec⟩ :=
    Eval.Payload.Sequence.readToken (response := respond) (r := rs) args via
      (inputs.extend (more := occupied live array 4 items) fun _ h => .inl (.inl h)) rd h.rest
      (readable (by decide))
      (writable (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (by decide) h.space
      (by rw [Core.Output.payload, Scan.read, parse]; simp) h.path.regs parse
  rw [ite_eq_left (by decide)] at route
  obtain ⟨rfl, trace⟩ := route
  exact ⟨entry, ⟨before, entry, via.trans trace, dec, step, rfl⟩, pc, tls, regs,
    keep, ok, opcode, iter, vec⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
