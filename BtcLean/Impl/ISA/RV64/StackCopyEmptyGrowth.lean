import BtcLean.Impl.ISA.RV64.StackCopyEmptyMove

/-!
  # Returning from the RV64 growth helper after an empty push

  The old array is discarded after relocation. The release must
  preserve the caller and the doubled array. The appended element
  has no payload to protect.

  Checked claims:
  * The helper releases exactly the old allocation and returns.
  * The published stack retains every old element and one null slot.
  * The allocator and release preserve all live executable images.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive)

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard canary old dest a : Word} {count : Nat}
  {m : Memory} {r : Nat → Word} {s t : State}

/-- The growth trace contains the doubled allocation, the relocation,
the release at the old size and the checked return instruction. -/
def NullGrowth (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp old dest : Word) (count : Nat) (s t : State) : Prop :=
  ∃ moved back last, NullMove p live response base sp old dest count s moved ∧
    ViaRelease p (withBuffer live dest (48 * count)) response base sp old count moved back ∧
    CheckedTrace p back last ∧ (∃ width, fetch last = some (.jalr 0 1 0, width)) ∧
    CheckedStep p last t

/-- Every live executable image survives both runtime responses and
the checked instructions of the growth helper. -/
theorem NullGrowth.mapped {code : Array (BitVec 8)}
    (run : NullGrowth p live response base sp old dest count s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, ⟨_, alloc, move, _⟩, ⟨_, ask, _, resume⟩, tail, _, step⟩ := run
  have kept := move.mapped (alloc.mapped image ex (beforeMove_prior span)) ex.2
  exact CheckedTrace.mapped (tail.tail step)
    (resume.2.2.mapped (span.mono (fun _ h => .inl h)) (ask.1.mapped kept ex.2)) ex.2

/-- With equal source cursors the growth helper returns the enlarged
stack with the existing headers in order and the null slot at the end. -/
theorem returns_nullGrowth (env : GrowthInputs p live m r base sp guard canary old count)
    (source : readLE m (r 12 + 8) 8 = readLE m (r 12) 8)
    (header : GrowRuntime p (beforeMove live old count) response base sp count ⟨base, r, m⟩)
    (runtime : ∀ dest t, ReleaseRuntime p (withBuffer live dest (48 * count))
      response base sp old count t) :
    ∃ dest t, NullGrowth p live response base sp old dest count ⟨base, r, m⟩ t ∧
      Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count) ∧
      Grown live r sp old dest 0 count m [] t := by
  obtain ⟨dest, ⟨addr, next, mem⟩, path, array, pc, moving, saved, kept, inserted, prior⟩ :=
    relocateNull env source header
  dsimp only at pc moving saved kept inserted prior
  subst addr
  have slotLive : Span (withBuffer live dest (48 * count)) dest (48 * count) :=
    bufferLive (Eval.Payload.freshPrior array (fun _ h => .inl h))
  have retain {a : Word} {n : Nat} (span : Span live a n) :
      Span (withBuffer live dest (48 * count)) a n := span.mono (fun _ h => .inl h)
  obtain ⟨key, valid, value, gap, outside⟩ := env.key
  obtain ⟨stack, read, write, align, away⟩ := env.stackVec
  have here := env.code.after kept
  have limit := (env.full.1.after fun i hi =>
    kept _ _ (stack.field i 8 hi) (away.field i 8 hi)).2.2
  obtain ⟨back, via, before, out, trace, atRet, step, link, restored, header, same⟩ :=
    returns_moved here.mapped env.exec (retain here.span) env.overflow.2
      (env.overflow.1.after kept).mapped (env.release.after kept).mapped env.fetch
      env.array.1.1 env.depth.1 env.depth.2 (Spend.rvSlot read align (by decide)
        (by decide) (by decide)) limit moving write align env.frame.2.1
      (retain env.frame.1) away env.caller.2.2 env.caller.1 env.caller.2.1 valid
      (retain key) outside ((kept _ _ key gap).trans value) saved (runtime dest _)
  have separate := (array.apart (beforeMove_prior stack)).flip
  have slots (j : Nat) (hj : j ≤ count) (i : Nat) (hi : i + 8 ≤ 24) :
      readLE out.mem (dest + word (24 * j) + word i) 8 =
      readLE mem (dest + word (24 * j) + word i) 8 := by
    have fits : 24 * j + 24 ≤ 48 * count := by have := env.depth.1; omega
    exact same _ _ ((slotLive.field _ _ fits).field i 8 hi) ((separate.field _ _ fits).field i 8 hi)
  exact ⟨dest, out, ⟨_, back, before, path, via, trace, atRet, step⟩, array, link, restored, header,
    ⟨inserted.1.after (slots count le_rfl), by simp⟩,
    fun j hj a b c h => (prior j hj a b c h).after (slots j hj.le),
    fun a k span free sep => (same a k (retain span) sep).trans (kept a k span free)⟩

end BtcLean.Impl.ISA.RV64.StackCopy
