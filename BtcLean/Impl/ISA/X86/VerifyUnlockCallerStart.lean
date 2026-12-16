import BtcLean.Impl.ISA.X86.VerifyUnlockCaller

/-!
  # Actual caller saves from the locking call through HASH160

  The inherited stack changes twice during OP_DUP and HASH160.
  The caller's two save areas, template inputs and empty backup are separate from
  the main header, hash scratch, reader and released objects.

  Checked claims:
  * Both interpreter and verifier register saves survive the
    actual locking call, both hash services and hash publication.
  * The template inputs still come from the original locking caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The saves and backup at the second CALL survive OP_DUP, the
next opcode read and all four hash method responses. -/
theorem Writing.caller
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result) : Caller result.mem := by
  obtain ⟨old, v, t, u, req, dest, _, copy, _, entered, request, _, _, mem, space, ready, _⟩ :=
    h.prior.prior
  obtain ⟨s, lock, _, entry, _, kept, _⟩ := copy
  obtain ⟨caller, setup, _, state, _⟩ := entered
  obtain ⟨_, _, _, exit, _, _, _, _, _, _, _, _, _, _, writes⟩ := state
  have before (a n) (span : Span live a n) (child : DisjointRead low 136 a n)
      (frame : DisjointRead sp 1856 a n) (obj : DisjointRead (sp + 1984#64) 24 a n)
      (record : DisjointRead (sp + 2304#64) 40 a n) (status : DisjointRead (registers 9) 4 a n) :
      readLE u.mem a n = readLE s.mem a n := by
    have depth := Eval.Numeric.childGap lock.inputs.copy.depth child
    have away : DisjointRead sp 1848 a n := fun i hi => le_trans (by decide) (frame i hi)
    have fix := kept a n (span.mono fun _ h => .inl h) (child.storeField 16 120 (by decide))
      (frame.storeField 736 24 (by decide))
      (by rw [lock.call.2.2.2.2.2.1]; exact obj)
    rw [writes.externalRead depth away, fix, entry.2.2.2.2.1 a n depth away,
      lock.call.2.2.2.2.2.2.2.2.2.2.1]
    exact Eval.pending_read _ ⟨record.storeField 36 4 (by decide),
      record.storeField 33 1 (by decide), fun _ => status⟩
  have reached : Caller u.mem := by
    refine ⟨?_, ?_, caller, setup.call, exit.kept, ?_⟩
    all_goals simp (disch := first | exact held (by decide) |
      exact separate (by decide) (by decide) (by decide)) only [Saved, Backup, ChoiceFields, before]
    · exact lock.saved.2.2.1
    · exact lock.backup
    have input := lock.saved.2.2.2.1
    exact ⟨lock.bit, input.2.2.2.1, input.2.1, lock.saved.2.2.2.2.1⟩
  have fx := (digestFrame request mem ready h.prior.path h.frame).extend
    (ripemd := ripemd) (result := result) sha.effects ripe.effects
  exact reached.after fun _ _ span gap frame _ _ =>
    fx _ _ gap (frame.storeField 960 784 (by decide)) (bufferAway space span)

omit supplied in
/-- Both deletes and publication of the new digest leave the
interpreter's own saves and the incoming verifier saves intact. -/
theorem HashComplete.callerReads
    (h : HashComplete hash signature key ptr address array fresh call result ended) :
    CallerReads result.mem ended.mem := by
  obtain ⟨copied, released, after, ⟨returned, request, alloc, stub, base, reserve, move, done⟩,
    del, step⟩ := h.via
  intro a n span gap frame obj _
  have link : DisjointRead (sp - 8) 8 a n := gap.storeField 4096 8 (by decide)
  have head : DisjointRead (sp + 1992#64) 8 a n := obj.storeField 8 8 (by decide)
  have slot := ((base.stack.apart span).field 48 24 (by decide)).flip.storeField 8 8
    (by decide)
  rw [step.2.2.1, del.readAt link (frame.storeField 56 8 (by decide)) head slot,
    (done.kept reserve move).low base.release.slots span link, base.release.readAt link head]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
