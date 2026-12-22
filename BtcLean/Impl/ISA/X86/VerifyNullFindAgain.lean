import BtcLean.Impl.ISA.X86.VerifyNullFindRead

/-!
  # The null search either copies a token or stops at the end

  Checked claims:
  * Successful reads copy the complete token to the temporary result.
  * The empty suffix returns false and leaves the accumulated bytes intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- A successful token read of width n returns to the copy loop
with both endpoint addresses and the retained bytes intact. -/
theorem NullFindReady.again
    (ready : NullFindReady hash r i bytes s)
    (size : hash.length = 20) (limit : i ≤ 25) (room : bytes.length ≤ 25)
    (parse : ∃ token rest, Scan.read ((Script.payToPubKeyHashScript hash).drop i) =
      some (token, rest) ∧ token.byteSize = n) :
    ∃ t, CheckedTrace permissions s t ∧ FindReads s.mem t.mem ∧
      NullFindLoop hash r (lockAt i) (lockAt (i + n)) bytes t := by
  have ok : ∀ p op value,
      Core.ReadResult ((Script.payToPubKeyHashScript hash).drop i) (lockAt i) p op value →
      value = 1 ∧ p = lockAt (i + n) := by
    obtain ⟨token, rest, read, width⟩ := parse
    intro p op value result
    rw [Core.ReadResult, read] at result
    rw [lockAt_add, ← width]
    exact ⟨result.1, result.2.2⟩
  obtain ⟨u, path, frame, got⟩ := ready.readAt size limit room true ok
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, t, step, site, fs, mem, len, _, regs⟩ :=
    readerAgain (fs := u.fsBase) (f := u.flags) (got.inputs.source.findCode size) ex
      got.slots.stack (readable (by decide)) got.locals.spill got.locals.input room
  have pc : u.pc = coreAMD64FindAndDeleteBase + 433 := got.pc
  rw [← pc] at step
  change CheckedTrace permissions u t at step
  refine ⟨t, path.trans step, by rw [mem]; exact frame, site,
    ⟨(regs 4 (by decide) (by decide)).trans got.slots.stack, fs.trans got.frame.1,
      step.direction.trans got.frame.2⟩,
    (regs 3 (by decide) (by decide)).trans got.slots.cursor, len,
    (regs 13 (by decide) (by decide)).trans got.slots.removed,
    (regs 14 (by decide) (by decide)).trans got.slots.pattern,
    (regs 15 (by decide) (by decide)).trans got.slots.stop, ?_, ?_, ?_⟩
  · rw [mem]
    exact got.inputs
  · rw [mem]
    exact got.saved
  rw [mem]
  exact got.locals

/-- The empty suffix returns false and takes the publication branch
without advancing the cursor or changing the accumulated script. -/
theorem NullFindReady.exhausted
    (ready : NullFindReady hash r 25 bytes s)
    (size : hash.length = 20) (room : bytes.length ≤ 25) :
    ∃ t, CheckedTrace permissions s t ∧ FindReads s.mem t.mem ∧
      NullFindRead hash r 25 0 bytes false t := by
  apply ready.readAt size (by decide) room
  intro p op value result
  have empty := List.drop_eq_nil_of_le (Spend.keyHashLength size).le
  rw [empty, Core.ReadResult, Scan.read] at result
  exact ⟨result.1, result.2.2.trans (BitVec.add_zero _)⟩

/-- A checked reader result and the next copy iteration append the
whole token at i while preserving both scripts and the caller. -/
theorem NullFindReady.copy (ready : NullFindReady hash r i bytes s)
    (size : hash.length = 20) (live : i ∈ [0, 1, 2, 23, 24])
    (width : n = if i = 2 then 21 else 1) (input : i + n ≤ 25)
    (room : bytes.length + n ≤ 25) :
    ∃ t, FindSteps s t ∧ FindReads s.mem t.mem ∧
      NullFindTest hash r (lockAt (i + n)) (bytes ++ lockSlice hash i n) t := by
  obtain ⟨u, read, frame, loop⟩ :=
    ready.again size (by omega) (by omega) (lockAt_token size live width)
  obtain ⟨t, cp, test⟩ := loop.interval size room input
  exact ⟨t, .tail (.single (.inl read)) (.inr ⟨i, _, n, input, room, cp⟩),
    frame.trans (cp.reads room), test⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
