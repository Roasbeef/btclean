import BtcLean.Impl.ISA.RV64.VerifyBothNullPop
import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullSelect

/-!
  # Popping the two null operands on RV64

  The empty key needs no release. Distinguish the absence of a
  signature allocation from a signature that owns storage.

  Checked claims:
  * Both empty operands are popped by checked instructions alone.
    The interpreter selects the false result in the original array.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifyWitness (sp away)
open Core.SequencePool (headers payload)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {v x : State} {ctx : LoopFrame}

open Tokenizer (word)
open Core.StackItems (prior)
open Verify (child)

/-- With a null key only the signature can own a payload to delete. -/
def ZeroKeyRemoval (signature : List UInt8) (v x : State) : Prop :=
  if signature = [] then CheckedTrace permissions v x else
    ∃ u, CheckedTrace permissions v u ∧
      DeleteAt (payload 0) signature.length (coreRV64EvalScriptBase + 7438) u x

/-- Selecting false leaves an empty stack with space for its result. -/
structure ZeroKeySelectedFalse (signature : List UInt8) (v x w : State) : Prop where
  /-- The only possible allocation belonged to the signature. -/
  pop : ZeroKeyRemoval signature v x
  /-- The interpreter branches on the decision byte. -/
  select : CheckedTrace permissions x w
  /-- The next instructions publish the selected false vector. -/
  pc : w.pc = coreRV64EvalScriptBase + 7474
  /-- The destination is the original first item. -/
  slot : w.regs 25 = headers 4
  /-- The source is the empty Boolean. -/
  source : w.regs 26 = booleanVector false
  /-- The selected length is zero. -/
  length : w.regs 8 = booleanLength false
  /-- All fields needed by the stack depth check remain live. -/
  regs : DepthRegs v.regs w.regs
  /-- Removing the operands only changes the end pointer. -/
  mem : w.mem = emptyItems v.mem (headers 4)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- If both headers are null, CHECKSIG consumes them and selects
the empty Boolean without a service call. -/
theorem VectorFramedResult.selectBothNull
    (entry : VectorFramedResult hash [] [] 0 0 (headers 4) false v ctx)
    (size : hash.length = 20) :
    ∃ x w, ZeroKeySelectedFalse [] v x w := by
  obtain ⟨_, dst, _, regs⟩ := entry.active.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  obtain ⟨contents, _, slots⟩ := entry.active.store.contents
  have gap : DisjointRead (sp + 64) 8 (headers 4) 96 :=
    (slots.apart (prior _ (ctx.span (by decide)))).flip
  obtain ⟨image, ex⟩ := entry.active.image.interpreter size
  obtain ⟨a, path, pc, bottom, endAt, keep, mem⟩ :=
    skipNullKey image ex entry.success head entry.active.store.header slots.1.2.1 (by decide)
      contents.tail.head.1.1
  rw [← entry.pc] at path
  have mapped := path.mapped image ex.2
  rw [mem] at mapped
  obtain ⟨x, steps, target, slot, hold, same⟩ :=
    skipBothNull mapped ex ((keep.1 9 (by decide)).trans head) bottom endAt slots.1.2.1
      (by decide) gap contents.head.1.1
  rw [← pc, ← mem] at steps
  have run : CheckedTrace permissions v x := path.trans steps
  have limit : readLE x.mem (sp + 56 + 16) 8 = headers 4 + 96 := by
    rw [same, emptyItems, store64, DisjointRead.read_store (away (by decide))]
    exact entry.active.store.header.2.2
  have value : readLE x.mem (child sp + 202) 1 = 0 := by
    rw [same, emptyItems, store64, DisjointRead.read_store (away (by decide))]
    exact entry.byte
  have live := keep.trans hold
  obtain ⟨w, test, loc, dest, source, len, preserved, post⟩ :=
    selectNullResult (run.mapped image ex.2) ex ((live.1 2 (by decide)).trans top)
      ((live.1 9 (by decide)).trans head) slot value limit
  rw [← target] at test
  exact ⟨x, w, by simpa only [ZeroKeyRemoval, ite_true] using run, test, loc, dest, source,
    len, live.trans preserved, post.trans same⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
