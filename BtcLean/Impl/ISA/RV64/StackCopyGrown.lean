import BtcLean.Impl.ISA.RV64.StackCopyRearrange

/-!
  # Publishing the larger RV64 Script stack

  The delete response protects the new array and its payload but may
  overwrite the old array. Earlier items are now read at their new
  indices. Earlier payloads survive if the caller keeps them live outside
  the frame and the stack header.

  Checked claims:
  * The checked release uses exactly the old allocation and byte size.
  * The helper restores the caller and publishes the increased length,
    doubled capacity and every element of the larger stack.
  * The old allocation lies outside the release protection.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard canary old dest buf ptr : Word} {count n cap : Nat}
  {m heap : Memory} {r regs : Nat → Word} {s t : State} {bytes : List UInt8}

/-- The new storage and the caller's live ranges survive deletion. -/
def afterMove (live : Word → Prop) (dest ptr : Word) (count n : Nat) :=
  withBuffer (withBuffer live dest (48 * count)) ptr n

/-- The original protected ranges remain live. -/
theorem afterMove_prior {a : Word} {k : Nat} (span : Span live a k) :
    Span (afterMove live dest ptr count n) a k :=
  span.mono (fun _ h => .inl (.inl h))

/-- The entire old allocation can be overwritten by the release.
The two new allocations lie in the protected ranges. -/
theorem releaseSpans (original : Heap.Fresh live p.readable p.writable 0 0 old (24 * count))
    (array : Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count))
    (storage : Heap.Fresh (bothArrays live old dest count) p.readable p.writable 0 0 ptr n) :
    Span (afterMove live dest ptr count n) dest (48 * count) ∧
    Span (afterMove live dest ptr count n) ptr n ∧
    Span (fun a => ¬afterMove live dest ptr count n a) old (24 * count) := by
  have smaller : Heap.Fresh live p.readable p.writable 0 0 dest (48 * count) :=
    freshPrior array (fun _ h => .inl h)
  have bytes : Heap.Fresh (withBuffer live dest (48 * count)) p.readable p.writable 0 0 ptr n :=
    freshPrior storage (fun _ h => h.imp_left (fun h => .inl h))
  have span := bufferLive original
  have apart := array.apart span
  have separate := storage.apart (span.mono (fun _ h => .inl h))
  refine ⟨(bufferLive smaller).mono (fun _ h => .inl h), bufferLive bytes, original.2.1.1, ?_⟩
  intro i hi member
  rcases member with (prev | slot) | byte
  · exact original.1.2.2.2 i hi prev
  · exact (Nat.not_lt_of_le (apart i hi)) slot
  · exact (Nat.not_lt_of_le (separate i hi)) byte

/-- On return the new stack contains the old elements in order and
one more element with the exact input bytes. -/
def Grown (live : Word → Prop) (r : Nat → Word) (sp old dest ptr : Word) (count : Nat)
    (m : Memory) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
  Output.Header t.mem (r 10) dest (dest + word (24 * (count + 1)))
    (dest + word (24 * (2 * count))) ∧
  Output.Holds t.mem (dest + word (24 * count)) ptr (ptr + word bytes.length) bytes ∧
  (∀ j, j < count → ∀ a b c,
    Output.Header m (old + word (24 * j)) a b c →
    Output.Header t.mem (dest + word (24 * j)) a b c) ∧
  ∀ a k, Span live a k → DisjointRead sp 112 a k → DisjointRead (r 10) 24 a k →
    readLE t.mem a k = readLE m a k

/-- Deleting the old array requires no access to its contents
after relocation. The checked return keeps the three new stack
pointers, all old headers and the appended bytes intact. -/
theorem returns_rearranged
    (env : GrowthInputs p live m r base sp guard canary old count)
    (array : Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count))
    (storage : Heap.Fresh (bothArrays live old dest count) p.readable p.writable 0 0 ptr
      bytes.length)
    (state : Rearranged live base sp guard canary old dest ptr count r m bytes s)
    (runtime : ReleaseRuntime p (afterMove live dest ptr count bytes.length)
      response base sp old count s) :
    ∃ back, ViaRelease p (afterMove live dest ptr count bytes.length)
        response base sp old count s back ∧
      Returns p back (Grown live r sp old dest ptr count m bytes) := by
  obtain ⟨pc, moving, saved, kept, inserted, prior⟩ := state
  obtain ⟨addr, next, mem⟩ := s
  dsimp only at pc moving saved kept inserted prior
  subst addr
  obtain ⟨slotLive, byteLive, _⟩ := releaseSpans env.array array storage
  obtain ⟨key, valid, value, gap, outside⟩ := env.key
  obtain ⟨stack, read, write, align, away⟩ := env.stackVec
  have here := env.code.after kept
  have limit := (env.full.1.after fun i hi =>
    kept _ _ (stack.field i 8 hi) (away.field i 8 hi)).2.2
  obtain ⟨back, via, before, out, trace, atRet, step, link, restored, header, same⟩ :=
    returns_moved here.mapped env.exec (afterMove_prior here.span) env.overflow.2
      (env.overflow.1.after kept).mapped (env.release.after kept).mapped env.fetch
      env.array.1.1 env.depth.1 env.depth.2 (Spend.rvSlot read align (by decide)
        (by decide) (by decide)) limit moving write align env.frame.2.1
      (afterMove_prior env.frame.1) away env.caller.2.2 env.caller.1 env.caller.2.1 valid
      (afterMove_prior key) outside ((kept _ _ key gap).trans value) saved runtime
  have v := beforeMove_prior (old := old) (count := count) stack
  have separate := (array.apart v).flip
  have gapData := (storage.apart (v.mono (fun _ h => .inl h))).flip
  have slots (j : Nat) (hj : j ≤ count) (i : Nat) (hi : i + 8 ≤ 24) :
      readLE out.mem (dest + word (24 * j) + word i) 8 =
      readLE mem (dest + word (24 * j) + word i) 8 := by
    have fits : 24 * j + 24 ≤ 48 * count := by have := env.depth.1; omega
    exact same _ _ ((slotLive.field _ _ fits).field i 8 hi) ((separate.field _ _ fits).field i 8 hi)
  refine ⟨back, via, before, out, trace, atRet, step, link, restored, header,
    ⟨inserted.1.after (slots count le_rfl), ?_⟩, ?_, fun a k span free sep =>
      (same a k (afterMove_prior span) sep).trans (kept a k span free)⟩
  · intro i hi
    have eq := same _ _ (byteLive.field i 1 (by omega)) (gapData.field i 1 (by omega))
    rw [readByte, readByte] at eq
    apply Eq.trans _ (inserted.2 i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · exact fun j hj a b c h => (prior j hj a b c h).after (slots j hj.le)

end BtcLean.Impl.ISA.RV64.StackCopy
