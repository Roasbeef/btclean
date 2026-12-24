import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultSignature

/-!
  # Consuming both CHECKSIG inputs

  The two sized deletes read their own capacities from the original
  stack. Neither depends on the hash method or on the decision byte.

  Checked claims:
  * The two deletes consume the key and then the signature at their exact sizes.
  * The next state has the original array with no active slots.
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
open Core.StackItems (prior)
variable {result : Bool}

/-- The key is released first, the signature second, and no new item
has yet been placed on the stack. Both release calls name the original
pointers and exact capacities from the stack storage. -/
structure OperandsReleased (signature key : List UInt8) (ptr address array : Word)
    (s t : State) : Prop where
  /-- Each call includes the checked path from its predecessor. -/
  path : ∃ u, DeleteAt address key.length (coreRV64EvalScriptBase + 7398) s u ∧
    DeleteAt ptr signature.length (coreRV64EvalScriptBase + 7438) u t
  /-- The next load will select the slot for the result. -/
  pc : t.pc = coreRV64EvalScriptBase + 7438
  /-- The interpreter still has all its loop registers. -/
  regs : DepthRegs s.regs t.regs
  /-- Only the end field has changed, and it points at the first slot. -/
  mem : t.mem = emptyItems s.mem array

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both operands are consumed in stack order under either saved-stack layout. -/
theorem FramedResult.consumeWith {ctx : LoopFrame}
    (h : FramedResult hash signature key ptr address array result s ctx)
    (size : hash.length = 20) :
    ∃ t, OperandsReleased signature key ptr address array s t := by
  obtain ⟨_, dst, _, regs⟩ := h.active.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  obtain ⟨contents, owned, slots⟩ := h.active.store.contents
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have gap : DisjointRead (sp + 64) 8 array 96 :=
    (slots.apart (prior _ (ctx.span (by decide)))).flip
  have pub := owned.tail.head.2.1.1
  have sig := owned.head.2.1.1
  obtain ⟨image, ex⟩ := h.active.image.interpreter size
  obtain ⟨a, path, pc, link, arg, count, keep, mem⟩ :=
    releaseKey (by decide) image ex h.success head h.active.store.header slots.1.2.1 align gap
      contents.tail.head pub
  rw [← h.pc] at path
  have first := h.active.image.deleteAt (length := key.length) size path pc link (by decide)
    ((keep.1 2 (by decide)).trans top) arg pub count
  have mapped := path.mapped image ex.2
  rw [mem] at mapped
  obtain ⟨b, steps, target, ret, buf, len, hold, same⟩ :=
    releaseSignature (r := a.regs) (by decide) mapped ex ((keep.1 9 (by decide)).trans head)
      h.active.store.header.1 slots.1.2.1 align gap contents.head sig
  rw [← link, ← mem] at steps
  have second := (first.image h.active.image).deleteAt (length := signature.length) size steps
    target ret (by decide) ((hold.1 2 (by decide)).trans ((keep.1 2 (by decide)).trans top))
    buf sig len
  exact ⟨⟨b.regs 1, b.regs, b.mem⟩, ⟨_, first, second⟩, ret,
    keep.trans hold, same⟩

/-- The checked interpreter consumes both arguments in stack order
without branching on the signature decision. -/
theorem AtResult.consume (h : AtResult hash signature key ptr address array result s)
    (size : hash.length = 20) :
    ∃ t, OperandsReleased signature key ptr address array s t := by
  exact h.framed.consumeWith size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
