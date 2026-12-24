import BtcLean.Impl.ISA.RV64.EngineWitnessFlagHashBack

/-!
  # The RV64 tokenizer after HASH160 with consensus flags

  The hash handler updates the main stack and leaves the counted
  dispatch's cursor and caller fields available to Step. Advance
  the checked loop using the same engine as the constructor.

  Checked claims:
  * The handler return still describes opcode one of the locking script.
  * Step advances to the commitment with the three original stack entries.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead storeLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m first second third : Memory} {s u z : State} {flags : Script.Flags}

private theorem origin
    (entered : ∃ t v w y, EnteredHash m sig hash signature key s t v w y ∧
      ShaCall sig signature key y u)
    (saved : HashKept u.mem z.mem) :
    ∃ t v, Dispatched m sig hash signature key s t v ∧ HashKept v.mem z.mem := by
  obtain ⟨t, v, _, y, entered, sha⟩ := entered
  refine ⟨t, v, entered.dispatch, HashKept.trans (heap := y.mem) ?_ ?_⟩
  · intro a n held gap depth
    have before := held.mono (fun _ h => lt_of_lt_of_le h
      (by decide : (window 2).toNat ≤ (window 4).toNat))
    have frame : DisjointRead (hashBase old) 296 a n :=
      gap.storeField ((hashBase old).toNat - 0x7000) 296 (by decide)
    exact (entered.call.keep before (frame.storeField 240 8 (by decide))).trans
      (entered.request.keep frame depth)
  apply HashKept.trans _ saved
  rw [sha.memory]
  exact .stack (shaStores_framed _ _ _ _) (by decide) (by decide)

/-- The original dispatcher, saved higher frame, returned stack and
checked final return determine the Step cursor and active script. -/
theorem hashReturnContext {post : State}
    (entered : ∃ t v w y, EnteredHash m sig hash signature key s t v w y ∧
      ShaCall sig signature key y u)
    (saved : HashKept u.mem z.mem)
    (stack : PublishedStack m z.mem sig signature key)
    (back : HashReturns post z)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript hash)) :
    PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript hash) 2 25 3 1 2 z := by
  obtain ⟨_, _, path, kept⟩ := origin entered saved
  obtain ⟨_, pc, top, thread, nil, nilData, _⟩ := back
  have env := (DigestLayout.setupIn ok).1
  have image : ParserImage permissions live m old 0x6000 := DigestLayout.imageIn ok
  have prior := path.call.input
  refine ⟨pc, top, thread, nil, nilData, ?_, ?_, stack.head,
    ⟨⟨?_, ?_, ?_, ?_⟩, image.afterTables ctx.outside stack.kept,
      ?_, ?_, (env.after stack.kept).disabled⟩, ?_, stack.index, stack.charge, stack.kept⟩
  · simp (disch := decide) only [PushFields, kept.read]
    exact path.call.fields
  · simp (disch := decide) only [SavedCalls, kept.read]
    exact path.call.calls
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.view.basePtr
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.view.size
  · rw [kept.read _ _ (by decide) (by decide) (by decide)]
    exact prior.view.cursor
  · exact fun j hj => (stack.kept.byte ctx.backing ctx.outside.1 hj).trans (ctx.contents j hj)
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.capacity
  · exact (kept.read _ _ (by decide) (by decide) (by decide)).trans prior.clear
  rw [kept.read _ _ (by decide) (by decide) (by decide)]
  exact path.call.current

/-- The hash return preserves the charged cursor, current script,
saved callers and stack required by the original Step. -/
theorem ReturnedHash.context (run : ReturnedHash m sig hash signature key s u first second third z)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript hash)) :
    PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
      (Script.payToPubKeyHashScript hash) 2 25 3 1 2 z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, back⟩ := run.path
  exact hashReturnContext run.start.path run.held run.stack back ok ctx

/-- With the three published slots and the charged hash cursor,
Step returns to the loop and begins the commitment push. -/
theorem advanceHashStack
    (stack : PublishedStack m z.mem sig signature key)
    (context : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript hash) →
      PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
        (Script.payToPubKeyHashScript hash) 2 25 3 1 2 z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ∃ mid a, Returns permissions z (· = mid) ∧ mid.pc = btcdRV64ExecuteLoopBase + 40 ∧
      mid.regs 10 = 0 ∧ mid.regs 11 = 0 ∧ mid.regs 12 = 0 ∧ CheckedTrace permissions mid a ∧
      PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
        (Script.payToPubKeyHashScript hash) 2 25 3 2 2 a ∧
      HashItems m a.mem sig signature key ∧ a.mem = storeLE 8 z.mem (window 0 + 160) 2 := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  have after := context ctx
  unfold Constructed at built
  have clear := (objectsClear built apart).1
  obtain ⟨_, _, _, _, success⟩ := built
  have engine := (returnedFrame success).engine
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨before, mid, path, jump, last, pc, _, _, no, nil, val, stored,
      a, trace, same, ready⟩ :=
    after.nextStep ctx (DigestLayout.setupIn ok).1 images (DigestLayout.imageIn ok) engine clear
      small (by rw [keyHashLength size]; decide) (by decide)
  have sep : DisjointRead (window 0) 440 (window 2) (24 * 1003) :=
    separate (by decide) (by decide) (by decide)
  refine ⟨mid, a, ⟨before, mid, path, jump, last, rfl⟩, pc, no, nil, val, trace, ready,
    stack.items.keep ready.kept ?_ ?_, same.trans stored⟩
  · rw [same, stored]
    exact priorSlots_index sep (by decide) _ _
  rw [same, stored]
  exact stack.items.digest.advance _

/-- The interpreter returns to the loop, enters the next Step and
advances the ordinal without changing the live stack or digest. -/
theorem ReturnedHash.advance (run : ReturnedHash m sig hash signature key s u first second third z)
    (built : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) :
    ∃ mid a, Returns permissions z (· = mid) ∧ mid.pc = btcdRV64ExecuteLoopBase + 40 ∧
      mid.regs 10 = 0 ∧ mid.regs 11 = 0 ∧ mid.regs 12 = 0 ∧ CheckedTrace permissions mid a ∧
      PushReady live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
        (Script.payToPubKeyHashScript hash) 2 25 3 2 2 a ∧
      HashItems m a.mem sig signature key ∧ a.mem = storeLE 8 z.mem (window 0 + 160) 2 := by
  exact advanceHashStack run.stack (run.context ok) built ok size

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
