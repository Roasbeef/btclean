import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaCall
import BtcLean.Impl.ISA.RV64.VerifyVectorSha
import BtcLean.Impl.ISA.RV64.VerifyVectorConstructor

/-!
  # Calling the linked SHA-256 constructor with a null vector below the key

  Checked claims:
  * The first constructor sees the filled output, the canary and the same locking program.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Core.SequencePool (reader)
open Tokenizer (word)
open VerifySequenceFixture (kept)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached constructor retains the interpreter's saved
guard, both older stack items, the copied key and the complete
unread suffix of the locking program. -/
def VectorConstructorAt (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (t call out back u v : State)
    (start : State → Prop) : Prop :=
    let items := [(ptr, signature), (address, key), (fresh, key)]
    VectorShaAt sig hash signature key ptr address array fresh t call out back u start ∧
    AtCtor u v ∧ v.regs 20 = array + 48 ∧
    readLE v.mem 0xd04a98 8 = 0x6028 ∧ readLE v.mem 0x6028 8 = 0xc0ffee ∧
    readLE v.mem (child sp + 208) 8 = 0x10000 + 2 ∧
    readLE v.mem (child sp + 72) 8 = 2 ∧
    Core.ScriptRange v.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) ∧
    Core.Output.Header v.mem (child sp + 816) (reader 20) (reader 20 + 20) (reader 20 + 20) ∧
    (∀ i : Nat, i < 20 → v.mem (reader 20 + word i) = 0) ∧
    Core.Output.Holds v.mem (array + 48) fresh (fresh + word key.length) key ∧
    ∃ r, r 10 = sp + 56 ∧
      Eval.Payload.Sequence.Incoming permissions live v.mem r items array 4

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back u v : State} {start : State → Prop}

/-- The first constructor sees the filled output buffer, image,
canary and script from the very same handler invocation. -/
theorem VectorShaAt.callSha (reached : VectorShaAt sig hash signature key ptr address array fresh
    t call out back u start) (h : VectorInput hash signature key ptr address array fresh t)
    (size : hash.length = 20) :
    ∃ v, VectorConstructorAt sig hash signature key ptr address array fresh t call out back u v
      start := by
  have before := reached
  obtain ⟨buffer, _, ready, cursor, count, rest, _, r, dst, stack⟩ := reached
  obtain ⟨v, ctor⟩ := ready.constructorEntry (buffer.vectorHelpers size h ready)
  obtain ⟨cell, value⟩ := buffer.vectorCanary h ready ctor
  have atCall := ctor
  obtain ⟨_, _, _, _, _, _, slot, _, _, frame, _⟩ := ctor
  obtain ⟨_, _, _, addr, _, _, header, zero, _⟩ := ready
  have liveStack := stack.afterFrame frame (kept (by decide)) (by rw [dst]; exact away (by decide))
  have keySlot := liveStack.contents.1.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at keySlot
  refine ⟨v, before, atCall,
    slot.trans addr, cell, value, (frame _ _ (away (by decide))).trans cursor,
    (frame _ _ (away (by decide))).trans count, rest.after ?_, header.after ?_, ?_,
    keySlot, r, dst, liveStack⟩
  · intro i hi
    have len : (20 :: (hash ++ [136, 172])).length = 23 := by simp [size]
    rw [len] at hi
    exact frame.byte (away (by decide)) hi
  · intro i hi
    have gap : DisjointRead (child sp + word 1352) 104 (child sp + 816) 24 := away (by decide)
    exact frame _ _ (gap.field i 8 hi)
  intro i hi
  exact (frame.byte (away (by decide)) hi).trans (zero i hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
