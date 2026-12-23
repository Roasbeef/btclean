import BtcLean.Impl.ISA.RV64.VerifyZeroKeyRipemdFinish

/-!
  # Returning the empty-key digest to the locking interpreter

  Checked claims:
  * All four calls preserve the loop registers and saved arguments.
  * The digest and the original null vectors reach the interpreter return site.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Tokenizer (word)

variable {r : Nat → Word}
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}
open Eval.Payload.Sequence (protectSpan)
open BtcLean.Impl.ISA.Core
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The whole hash computation changes no read disjoint from the
temporary region and the 20-byte result allocation. -/
theorem EmptyRipemdFinalizing.outside {a : Word} {n : Nat}
    (entry : EmptyRipemdFinalizing sig hash signature key ptr address array fresh one two three
      x z v w u t start) (fourth : Memory)
    (temp : DisjointRead 0x7000 3224 a n)
    (dst : DisjointRead (reader 20) 20 a n) :
    readLE (ripemdFinalized fourth t).mem a n = readLE x.mem a n :=
  entry.read fourth (by simpa using temp.storeField 0 scratchSize (by decide))
    (temp.storeField 2984 104 (by decide)) (temp.storeField 3192 32 (by decide))
    (temp.storeField 2784 96 (by decide)) dst

/-- All three existing stack elements survive the four method calls
and the intervening constructor and caller instructions. -/
theorem EmptyRipemdFinalizing.stack
    (entry : EmptyRipemdFinalizing sig hash signature key ptr address
    array fresh one two three x z v w u t start) (fourth : Memory) :
    ∃ r, r 10 = sp + 56 ∧
      Eval.Payload.Sequence.Incoming permissions live (ripemdFinalized fourth t).mem r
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
theorem EmptyRipemdFinalizing.image
    (entry : EmptyRipemdFinalizing sig hash signature key ptr address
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

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)

variable {r : Nat → Word}
open VerifySequenceFixture (live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- For every fourth response the caller receives the expected
20-byte digest and can continue at the linked return site. -/
theorem EmptyRipemdFinalizing.hashed
    (entry : EmptyRipemdFinalizing sig hash signature key ptr address
    array fresh one two three x z v w u t start) (fourth : Memory) :
    VectorHashed signature key ptr address array fresh (ripemdFinalized fourth t) := by
  have start := entry.1.1.1.writing
  have facts := entry
  obtain ⟨_, _, _, _, _, link, top, _⟩ := facts
  exact ⟨link, top, entry.holds fourth, start.destination, entry.image fourth, start.exec,
    entry.stack fourth⟩

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s a : State} {fourth : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- A reached Write preserves the loop registers and all reads
outside the temporary region and the digest allocation. -/
theorem EmptyWriting.origin
    (entry : EmptyWriting sig hash signature key ptr address array fresh x start) :
    ∃ s, start s ∧
      LoopRegs s.regs x.regs ∧ HashFrame s.mem x.mem := by
  obtain ⟨s, call, ret, back, prep, ctor, done, before, init, _, mem, same⟩ := entry.prior
  obtain ⟨ready, enter, _⟩ := before
  obtain ⟨buffer, _, published, _⟩ := ready
  obtain ⟨prior, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clear, _⟩ := buffer
  obtain ⟨_, _, _, _, held, built, _⟩ := published
  obtain ⟨_, _, _, _, _, _, _, liveRegs, _, writes, _⟩ := enter
  obtain ⟨_, _, _, _, _, preserved, effect, _⟩ := init
  refine ⟨s, prior, ?_, ?_⟩
  · intro j hj
    refine (same j ?_).trans ((preserved j ?_).trans ((liveRegs j hj).trans (held j hj)))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega
  intro a n gap dst
  have localGap : DisjointRead (child sp + 816) 24 a n := gap.storeField 2448 24 (by decide)
  rw [mem, effect, constructed_frame _ _ _ (gap.storeField 1600 1488 (by decide)),
    writes _ _ (gap.storeField 2984 104 (by decide)), built,
    Eval.Hash.outside ret.mem localGap dst]
  exact clear a n localGap

/-- The complete path from the first SHA call through RIPEMD-160
Finalize preserves all the loop registers. -/
theorem EmptyRipemdFinalizing.loop
    (run : EmptyRipemdFinalizing sig hash signature key ptr address array
    fresh one two three x z v w u t start) (fourth : Memory) :
    LoopRegs x.regs (ripemdFinalized fourth t).regs := by
  obtain ⟨write, _, _, callFin, _⟩ := run
  obtain ⟨entered, init, _, _, callWrite, _⟩ := write
  obtain ⟨sha, _, _, ctor, _⟩ := entered
  obtain ⟨_, _, _, _, _, abi, _⟩ := init
  intro j hj
  have keep : j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega
  unfold ripemdFinalized
  rw [(returned_abi ..).2 j keep, callFin j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)]
  unfold ripemdWritten
  rw [(returned_abi ..).2 j keep, callWrite j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega), abi j keep,
    ctor j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)]
  unfold afterFinalize
  rw [(returned_abi ..).2 j keep, sha.saved j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)]
  exact (returned_abi ..).2 j keep

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State} {fourth : Memory}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The constructor preserves the control words and actual flag
argument of any locking call whose state satisfies the recorded entry condition. -/
theorem EmptyWriting.controlFrom {start : State → Prop} {flags : Word}
    (entry : EmptyWriting sig hash signature key ptr address array fresh x start)
    (initial : ∀ t, start t → LoopData t.mem flags) :
    LoopData x.mem flags := by
  obtain ⟨s, _, ret, _, _, _, _, before, init, _, mem, _⟩ := entry.prior
  obtain ⟨ready, enter, _⟩ := before
  obtain ⟨buffer, _, published, _⟩ := ready
  obtain ⟨prior, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clear, _⟩ := buffer
  obtain ⟨_, _, _, _, _, built, _⟩ := published
  obtain ⟨_, _, _, _, _, _, _, _, _, writes, _⟩ := enter
  obtain ⟨_, _, _, _, _, _, effect, _⟩ := init
  apply (initial s prior).after
  intro i hi
  have callee : DisjointRead (child sp + -32) 32 (child sp) 352 := away (by decide)
  have sha : DisjointRead receiver 104 (child sp) 352 := away (by decide)
  have localVec : DisjointRead (child sp + 816) 24 (child sp) 352 := away (by decide)
  have dst : DisjointRead (reader 20) 20 (child sp) 352 := away (by decide)
  rw [mem, effect, constructed_read _ (callee.field i 8 hi) (sha.field i 8 hi),
    writes _ _ (sha.field i 8 hi), built,
    Eval.Hash.outside ret.mem (localVec.field i 8 hi) (dst.field i 8 hi)]
  exact clear _ _ (localVec.field i 8 hi)

/-- All four method responses and the second constructor preserve
the same controls as the first call, for an arbitrary flag argument. -/
theorem EmptyRipemdFinalizing.keepControl {start : State → Prop} {flags : Word}
    (run : EmptyRipemdFinalizing sig hash signature key ptr address array
      fresh one two three x z v w u t start) (fourth : Memory) (ctrl : LoopData x.mem flags) :
    LoopData (ripemdFinalized fourth t).mem flags := by
  apply ctrl.after
  intro i hi
  have low : DisjointRead 0x7000 scratchSize (child sp) 352 := away (by decide)
  have sha : DisjointRead receiver 104 (child sp) 352 := away (by decide)
  have temp : DisjointRead intermediate 32 (child sp) 352 := away (by decide)
  have ri : DisjointRead ripemdReceiver 96 (child sp) 352 := away (by decide)
  have dst : DisjointRead (reader 20) 20 (child sp) 352 := away (by decide)
  exact run.read fourth (low.field i 8 hi) (sha.field i 8 hi) (temp.field i 8 hi)
    (ri.field i 8 hi) (dst.field i 8 hi)

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
