import BtcLean.Impl.ISA.RV64.VerifyKeyHashFramedResult
import BtcLean.Impl.ISA.RV64.VerifyVectorFramedResult

/-!
  # The interpreter state after EvalChecksig

  EvalScript checks the status before it consumes the operands.
  Its decision byte, opcode and reader header lie in separate slots.

  Checked claims:
  * The linked continuation retains both operands, the reader and all loop fields.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Eval.Dup (LoopRegs)

variable {result : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the interpreter's continuation the original inputs and the
separate signature decision are both available. -/
structure AtResult (hash signature key : List UInt8) (ptr address array : Word)
    (result : Bool) (v : State) : Prop where
  /-- The actual continuation checks the operation status next. -/
  pc : v.pc = coreRV64EvalScriptBase + 7352
  /-- The helper let the operation continue. -/
  success : v.regs 10 = 1
  /-- The caller can read the exact Boolean from its own frame. -/
  byte : readLE v.mem (child sp + 202) 1 = if result then 1 else 0
  /-- The dispatch slot identifies CHECKSIG. -/
  op : readLE v.mem (child sp + 204) 4 = 172
  /-- The reader no longer holds any token payload. -/
  readerHeader : Core.Output.Header v.mem (child sp + 312)
    (reader 20) (reader 20) (reader 20 + 20)
  /-- The depth calculation can reuse the inverse loaded before the call. -/
  inverse : v.regs 20 = 0xaaaaaaaaaaaaaaab
  /-- The signature and key are still the two active stack elements. -/
  active : Active hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) v

/-- The plain result retains every field of its original caller. -/
theorem AtResult.framed (h : AtResult hash signature key ptr address array result v) :
    FramedResult hash signature key ptr address array result v plainLoop :=
  ⟨h.pc, h.success, h.byte, h.op, h.readerHeader, h.inverse, h.active⟩

/-- A framed return with the original plain loop supplies the plain result. -/
theorem FramedResult.plain
    (h : FramedResult hash signature key ptr address array result v plainLoop) :
    AtResult hash signature key ptr address array result v :=
  ⟨h.pc, h.success, h.byte, h.op, h.readerHeader, h.inverse, h.active⟩

/-- The original stack, flags, cursor and decision survive a change of caller
frame when it retains the same protected region and the saved flag word.
The key may be a null vector. -/
theorem HelperReturned.resumeVectorAt {ctx dst : LoopFrame} (h : HelperReturned result t u v)
    (call : VectorAtSigCall hash signature key ptr address array s t ctx)
    (read : ∀ {a : Word} {k : Nat},
      DisjointRead 0x7000 1632 a k → DisjointRead (child sp) 16 a k →
      DisjointRead (child sp + 202) 1 a k → DisjointRead Core.SequencePool.signatureBuffer 784 a k →
      readLE v.mem a k = readLE s.mem a k)
    (flags : dst.flags = ctx.flags) (region : dst.reserved = ctx.reserved)
    (carry : ∀ r, ctx.caller r s.mem → dst.caller r v.mem)
    (memory : CodeMemory hash signature key ptr address array t.regs u.mem) :
    VectorFramedResult hash signature key ptr address array result v dst := by
  obtain ⟨_, _, _, op, header, entry⟩ := call.entry
  have keep : LoopRegs s.regs v.regs :=
    fun j hj => (h.loop j hj).trans (call.preserved j hj)
  have prior := entry.preserved (t := ⟨v.pc, v.regs, s.mem⟩) rfl keep
  obtain ⟨r, stackArg, obj, caller, values⟩ := prior.caller
  have low : ∀ i : Nat, i + 8 ≤ 96 →
      readLE v.mem (child sp + 24 + word i) 8 =
      readLE s.mem (child sp + 24 + word i) 8 := by
    intro i hi
    apply read
    all_goals exact (show DisjointRead _ _ (child sp + 24) 96 from away (by decide)).field i 8 hi
  have high : ∀ i : Nat, i + 8 ≤ 144 →
      readLE v.mem (child sp + 208 + word i) 8 =
      readLE s.mem (child sp + 208 + word i) 8 := by
    intro i hi
    apply read
    all_goals exact (show DisjointRead _ _ (child sp + 208) 144 from away (by decide)).field i 8 hi
  have readerOk : Core.Output.Header v.mem (child sp + 312)
      (reader 20) (reader 20) (reader 20 + 20) := by
    apply header.after
    intro i hi
    apply read
    all_goals exact (show DisjointRead _ _ (child sp + 312) 24 from away (by decide)).field i 8 hi
  have code : ImageAt hash v.mem := by
    obtain ⟨pre, out, trace, _, last, rfl⟩ := h.path
    exact memory.image.trace (trace.tail last)
  obtain ⟨⟨a, b, c⟩, mask, cost, depth, policy, first, last, slots⟩ := entry.control
  have storage : Eval.Payload.Initial.Slots permissions dst.reserved v.mem (sp + 56)
      [(ptr, signature), (address, key)] array 4 (reader 20) 20 := by
    rw [region]
    have old := entry.store
    have current := h.store memory
    exact ⟨old.pos, old.fits, current.header,
      ⟨current.contents.1, old.contents.2⟩, old.reader⟩
  rw [← flags] at slots
  have inv : v.regs 20 = t.regs 20 := h.preserved.2.2.2.2.2.2.2.2.1
  refine ⟨h.pc, h.success, h.resultByte, ?_, readerOk, inv.trans call.inverse,
    code, ⟨⟨(low 0 (by decide)).trans a, (low 8 (by decide)).trans b,
      (low 16 (by decide)).trans c⟩, (low 40 (by decide)).trans mask,
      (low 48 (by decide)).trans cost, (low 72 (by decide)).trans depth,
      (low 88 (by decide)).trans policy, (high 128 (by decide)).trans first,
      (high 136 (by decide)).trans last, slots.after ⟨low 24 (by decide), low 32 (by decide),
        low 56 (by decide), low 64 (by decide)⟩⟩,
    prior.baseVersion, ⟨r, stackArg, obj, carry r caller, values⟩,
    (high 0 (by decide)).trans entry.current, ⟨_, readerOk⟩, storage⟩
  exact (read (away (by decide)) (away (by decide))
    (away (by decide)) (away (by decide))).trans op

/-- With a nonempty key the same return restores the original owned stack. -/
theorem HelperReturned.resumeAt {ctx dst : LoopFrame} (h : HelperReturned result t u v)
    (call : VectorAtSigCall hash signature key ptr address array s t ctx)
    (keyed : 0 < key.length)
    (read : ∀ {a : Word} {k : Nat},
      DisjointRead 0x7000 1632 a k → DisjointRead (child sp) 16 a k →
      DisjointRead (child sp + 202) 1 a k → DisjointRead Core.SequencePool.signatureBuffer 784 a k →
      readLE v.mem a k = readLE s.mem a k)
    (flags : dst.flags = ctx.flags) (region : dst.reserved = ctx.reserved)
    (carry : ∀ r, ctx.caller r s.mem → dst.caller r v.mem)
    (memory : CodeMemory hash signature key ptr address array t.regs u.mem) :
    FramedResult hash signature key ptr address array result v dst := by
  have back := h.resumeVectorAt call read flags region carry memory
  exact ⟨back.pc, back.success, back.byte, back.op, back.readerHeader, back.inverse,
    back.active.toOwned (by simp [memory.store.signed, keyed])⟩

/-- The interpreter resumes with its original control fields, both
vectors, empty reader, cursor and the one new signature result. -/
theorem HelperReturned.resumeWith (h : HelperReturned result t u v)
    (call : VectorAtSigCall hash signature key ptr address array s t)
    (keyed : 0 < key.length)
    (read : ∀ {a : Word} {k : Nat},
      DisjointRead 0x7000 1632 a k → DisjointRead (child sp) 16 a k →
      DisjointRead (child sp + 202) 1 a k → DisjointRead Core.SequencePool.signatureBuffer 784 a k →
      readLE v.mem a k = readLE s.mem a k)
    (callerFrame : PreservesCaller s.mem v.mem)
    (memory : CodeMemory hash signature key ptr address array t.regs u.mem) :
    AtResult hash signature key ptr address array result v := by
  exact (h.resumeAt (dst := plainLoop) call keyed read rfl rfl
    (fun _ caller => Caller.change caller callerFrame) memory).plain

/-- A helper using only the retired scanner frame and temporary
allocation can resume the same interpreter with its decision. -/
theorem HelperReturned.resume (h : HelperReturned result t u v)
    (call : VectorAtSigCall hash signature key ptr address array s t)
    (keyed : 0 < key.length) (before : HelperReads t.mem u.mem)
    (memory : CodeMemory hash signature key ptr address array t.regs u.mem) :
    AtResult hash signature key ptr address array result v := by
  apply h.resumeWith call keyed _ (h.caller call before) memory
  exact fun gap => h.read call before (gap.storeField 1056 576 (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
