import BtcLean.Impl.ISA.X86.VerifyUnlockSigLoop

/-!
  # Reading the final opcode into the existing vector

  The prior opcode left a zero-length vector with capacity twenty.
  The final read consumes OP_CHECKSIG without allocating or consulting
  an external reader result.

  Checked claims:
  * `SigLoop.invoke` reaches GetScriptOp with the actual empty vector.
  * `SigLoop.read` returns the CHECKSIG opcode at the script end.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

open Eval.Payload (SecondCall ReadKeeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader call receives the original lock script's one-byte
suffix and the entire existing vector. -/
theorem SigLoop.invoke (h : SigLoop hash array items checked next)
    (size : hash.length = 20) :
    CheckedArrives permissions next (fun start =>
      SecondCall coreAMD64EvalScriptBase sp 0x6000 (data + 24) (data + 25)
        (reader 20) 20 [172] next start (reader 20)) := by
  obtain ⟨last, rd, _⟩ := h.source.inputs (off := 24) (n := 1) size (by decide) (by decide)
  have code := region_mapped h.image 0 2048
  have ex := region_span (executable (a := coreAMD64EvalScriptBase)
    (n := coreAMD64EvalScript.size) (by decide) (by decide +kernel))
    (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have run := Eval.Reader.enterWith (f := next.flags) (op := 172) (tail := []) code
    (readable (by decide)) h.regs.1 h.regs.2.1 h.fields.refs
    (by rw [h.regs.2.2]; exact last) (by rw [h.regs.2.2]; exact readable (by decide))
    (by rw [h.regs.2.2]; exact readable (by decide)) ex rd h.rest h.iter h.header
  obtain ⟨valid, regs, flags, trace, child, stop, it, dst, vec, saved, script, area,
      entry, link, clear, hdr, writes⟩ := run
  rw [← h.pc, ← h.tls] at trace
  exact ⟨by rw [h.pc]; exact valid, _, trace, ⟨rfl, child, it, stop, dst, vec,
    rfl, h.tls, saved.trans h.regs.2.1.symm, script⟩, area, entry, link, clear, hdr, writes⟩

/-- The reached call and its checked RET leave a zero-length
payload in the original buffer and the opcode at the expected slot. -/
def SigRead (array : Word) (items : Items) (next entry : State) : Prop :=
  let keep := occupied live array 4 items
  Returns permissions next (· = entry) ∧ entry.pc = coreAMD64EvalScriptBase + 533 ∧
  entry.fsBase = 0x6000 ∧ Eval.Live sp (registers 6) entry.regs ∧
  ReadKeeps keep low sp next.mem entry.mem ∧ entry.regs 0 = 1 ∧
  readLE entry.mem (sp + 180#64) 4 = 172 ∧ readLE entry.mem (sp + 184#64) 8 = data + 25 ∧
  Core.Output.Holds entry.mem (sp + 288#64) (reader 20) (reader 20 + 20) []

/-- The same reader call returns opcode 172 without invoking the
allocator, advancing the interpreter cursor by exactly one byte. -/
theorem SigLoop.read (h : SigLoop hash array items checked next)
    (size : hash.length = 20) :
    ∃ entry, SigRead array items next entry := by
  obtain ⟨_, start, via, args⟩ := h.invoke size
  obtain ⟨_, rd, r, env⟩ := h.source.inputs (off := 24) (n := 1) size
    (by decide) (by decide)
  let rs := fun i => if i = 6 then registers 6 else r i
  have inputs : Eval.Payload.Inputs permissions live next.mem rs coreAMD64EvalScriptBase sp low
      0x6000 (registers 9) 0xc0ffee (data + 24) 1 :=
    ⟨env.reserved, env.copy, env.script, env.readable, env.reader, env.release⟩
  have parse : Script.Token.read 172 [] = some (⟨172, []⟩, []) := by decide +kernel
  obtain ⟨dest, entry, ⟨before, route, dec, step⟩, pc, tls, regs, keep, ok, opcode, iter, _,
      vec⟩ :=
    Eval.Payload.Sequence.readToken (response := respond) (r := rs) args via
      (inputs.extend (more := occupied live array 4 items) fun _ h => .inl (.inl h)) rd h.rest
      (readable (by decide))
      (writable (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (by decide) h.space
      (by rw [Core.Output.payload, Scan.read, parse]; simp) h.regs parse
  rw [ite_eq_left (by decide)] at route
  obtain ⟨rfl, trace⟩ := route
  exact ⟨entry, ⟨before, entry, via.trans trace, dec, step, rfl⟩, pc, tls, regs,
    keep, ok, opcode, iter, vec⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
