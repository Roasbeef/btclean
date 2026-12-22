import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdFinalized

/-!
  # RV64 Core preserves the Script stack across both hashes

  The four method responses can each leave different bytes
  on the callee stack. Only the 20-byte result lies outside
  that stack and the interpreter temporaries.

  Checked claims:
  * The same three items and the interpreter text remain available.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Payload.Sequence (protect protectSpan)
open BtcLean.Impl.ISA.Core

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The whole hash computation changes no read disjoint from the
temporary region and the 20-byte result allocation. -/
theorem RipemdFinalizing.outside {a : Word} {n : Nat}
    (entry : RipemdFinalizing sig hash signature key ptr address array fresh one two three
      x z v w u t start) (fourth : Memory)
    (temp : DisjointRead 0x7000 3224 a n)
    (dst : DisjointRead (reader 20) 20 a n) :
    readLE (ripemdFinalized fourth t).mem a n = readLE x.mem a n :=
  entry.read fourth (by simpa using temp.storeField 0 scratchSize (by decide))
    (temp.storeField 2984 104 (by decide)) (temp.storeField 3192 32 (by decide))
    (temp.storeField 2784 96 (by decide)) dst

/-- All three existing stack elements survive the four method calls
and the intervening constructor and caller instructions. -/
theorem RipemdFinalizing.stack (entry : RipemdFinalizing sig hash signature key ptr address
    array fresh one two three x z v w u t start) (fourth : Memory) :
    ∃ r, r 10 = sp + 56 ∧
      Eval.Payload.Sequence.Inherited permissions live (ripemdFinalized fourth t).mem r
        [(ptr, signature), (address, key), (fresh, key)] array 4 := by
  have start := entry.1.1.1.writing
  have space := start.destination
  obtain ⟨r, pointer, stack⟩ := start.stack
  have temp : Span live 0x7000 3224 := kept (by decide)
  have header : Span live (r 10) 24 := by rw [pointer]; exact kept (by decide)
  have apart : DisjointRead 0x7000 3224 (r 10) 24 := by rw [pointer]; exact away (by decide)
  obtain ⟨contents, owned, slots⟩ := stack.contents
  refine ⟨r, pointer, stack.pos, stack.fits, stack.header.after ?_,
    ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    stack.position, stack.marker⟩
  · intro i hi
    exact entry.outside fourth (apart.field i 8 hi)
      (space.apart (protectSpan (header.field i 8 hi)))
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 stack.fits)
    exact entry.outside fourth ((slots.apart (StackItems.prior _ temp)).flip.field i k bound)
      (space.apart ((StackItems.regionSpan _ slots.2.1.1).field i k bound))
  intro a k held gap
  exact entry.outside fourth (gap _ _ temp) (space.apart (held.mono fun _ h => .inl h))

/-- The linked interpreter is still mapped at the return site. -/
theorem RipemdFinalizing.image (entry : RipemdFinalizing sig hash signature key ptr address
    array fresh one two three x z v w u t start) (fourth : Memory) :
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript (ripemdFinalized fourth t).mem := by
  have low : DisjointRead 0x7000 3224 coreRV64EvalScriptBase coreRV64EvalScript.size :=
    away (by decide +kernel)
  have dst : DisjointRead (reader 20) 20 coreRV64EvalScriptBase coreRV64EvalScript.size :=
    away (by decide +kernel)
  intro i hi
  have fit : i + 1 ≤ coreRV64EvalScript.size := hi
  have eq := entry.outside fourth (low.field i 1 fit) (dst.field i 1 fit)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (entry.1.1.1.writing.image i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
