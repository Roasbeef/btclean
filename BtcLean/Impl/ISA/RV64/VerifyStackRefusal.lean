import BtcLean.Impl.ISA.RV64.VerifyStackAnswer
import BtcLean.Impl.ISA.RV64.VerifyBackupDerFailure

/-!
  # VerifyScript's answer to a refused signature encoding

  With BIP66 active the helper refuses a signature that is not strict DER.
  The interpreter then fails with both operands still on its stack, and
  VerifyScript releases them.

  Checked claims:
  * The interpreter returns zero and keeps the helper's status.
  * The verifier releases the saved stack and both operands.
  * The caller reads verdict zero and the DER error.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (headers reader signatureBuffer Earlier)
open StackItems (Items)
open Eval.Dup (LoopRegs)
open Eval.Payload.Sequence (Position protect)
open Verify
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept)
open KeyHash (StackRoom ScriptImage SignatureStore DeleteAt releaseReaderFrom)
open Flagged (registers failedCheckSig)

set_option maxRecDepth 65536

variable {m heap : Memory} {c t w out : State} {sig pk signature key : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array p q : Word} {capacity index cap : Nat}
  {items : Items} {empty : Bool}

/-- From the dispatch to the refusal every read outside the interpreter's
scratch slots, the helper's memory and the status keeps its value. -/
def RefusalReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead 0x7000 1648 a k → DisjointRead (child sp + 72) 8 a k →
    DisjointRead (child sp + 202) 1 a k → DisjointRead signatureBuffer 0x300000 a k →
    DisjointRead 0x4000 4 a k → readLE heap a k = readLE m a k

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The state after the helper's return with a refusal. -/
structure Refusal (script : List UInt8) (c w : State) : Prop where
  /-- Control is at the instruction after the call. -/
  pc : w.pc = coreRV64EvalScriptBase + 7352
  /-- The helper reports a failure. -/
  failed : w.regs 10 = 0
  /-- The interpreter's registers are intact. -/
  loop : LoopRegs c.regs w.regs
  /-- All other memory is intact. -/
  reads : RefusalReads c.mem w.mem
  /-- The status names the DER error. -/
  status : (readLE w.mem 0x4000 4).truncate 32 = 23
  /-- The linked image is intact. -/
  image : ScriptImage script w.mem

/-- The interpreter's return with a failure. -/
structure Failed (cap : Nat) (w out : State) : Prop where
  /-- The interpreter releases its reader and returns. -/
  path : ∃ start back, CheckedTrace permissions w start ∧
    DeleteAt (reader cap) cap (coreRV64EvalScriptBase + 606) start back ∧
    Returns permissions back (· = out)
  /-- Control is at the instruction after the verifier's second call. -/
  pc : out.pc = coreRV64VerifyScriptBase + 328
  /-- The result register reports the failure. -/
  failed : out.regs 10 = 0
  /-- No memory has changed. -/
  mem : out.mem = w.mem

/-- The refusal leaves the untouched addresses alone. -/
theorem Refusal.untouched (h : Refusal pk c w) {a : Word} {k : Nat} (safe : Untouched a k) :
    readLE w.mem a k = readLE c.mem a k := by
  unfold Untouched at safe
  have one : (child sp + 72).toNat = 0x76a8 := rfl
  have three : (child sp + 202).toNat = 0x772a := rfl
  have five : (0x7000 : Word).toNat = 0x7000 := rfl
  have seven : signatureBuffer.toNat = 0x4600000 := rfl
  have eight : (0x4000 : Word).toNat = 0x4000 := rfl
  exact h.reads a k (away (by omega)) (away (by omega)) (away (by omega)) (away (by omega))
    (away (by omega))

/-- The failed opcode ends the interpreter's run. -/
theorem AtLock.fail (h : AtLock flags sig pk tokens array capacity items t)
    (small : pk.length ≤ 10000) (pos : 0 < cap) (bound : cap ≤ 520) {stack : Items}
    {fresh cursor : Word} {count : Nat}
    (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp) 0x6028 0xc0ffee
      (0x10000 + word pk.length) t.regs m stack fresh count (reader cap) cap cursor c index)
    (refused : Refusal pk c w) :
    ∃ out, Failed cap w out ∧ GetOp.Restored t.regs out.regs ∧ ScriptImage pk out.mem := by
  obtain ⟨⟨top, gp, tp, _⟩, _⟩ := at'.regs
  have zone {a : Word} {k : Nat} (safe : (0x7670 ≤ a.toNat ∧ a.toNat + k ≤ 0x76a8 ∨
      0x76b0 ≤ a.toNat ∧ a.toNat + k ≤ 0x772a ∨ 0x772b ≤ a.toNat ∧ a.toNat + k ≤ 0x1000000)) :
      readLE w.mem a k = readLE c.mem a k := by
    have one : (child sp + 72).toNat = 0x76a8 := rfl
    have three : (child sp + 202).toNat = 0x772a := rfl
    have five : (0x7000 : Word).toNat = 0x7000 := rfl
    have seven : signatureBuffer.toNat = 0x4600000 := rfl
    have eight : (0x4000 : Word).toNat = 0x4000 := rfl
    exact refused.reads a k (away (by omega)) (away (by omega)) (away (by omega))
      (away (by omega)) (away (by omega))
  obtain ⟨code, ex⟩ := refused.image.interpreter small
  obtain ⟨a, path, loc, stk, global, thread, bit, first, last, mem⟩ :=
    failedCheckSig code ex ((refused.loop 2 (by decide)).trans top) refused.failed
      ((zone (by decide)).trans at'.frame.alt) ((zone (by decide)).trans at'.frame.last)
  rw [← refused.pc] at path
  have current := refused.image.trace path
  obtain ⟨_, vec⟩ := at'.vector
  have head : Core.Output.Header a.mem (child sp + 312) (reader cap) _
      (reader cap + word cap) := vec.after fun i hi => by
    have loc : (child sp + 312 + BitVec.ofNat 64 i).toNat = 0x7798 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (child sp + 312).toNat = 0x7798 := rfl
      omega
    rw [mem]
    exact zone (by omega)
  obtain ⟨_, cell, _, _, _, guard, _⟩ := at'.frame.check
  obtain ⟨saved, before, frame⟩ := at'.frame.saved
  have buf : reader cap ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [SequencePool.reader_nat pos bound] at this
    simp at this
  have key' : readLE a.mem 0x6028 8 = 0xc0ffee := by
    rw [mem]
    exact (refused.untouched (.inr (.inl (by decide)))).trans guard
  have cell' : readLE a.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 := by
    rw [mem]
    exact (zone (.inr (.inr (by decide)))).trans (by simpa using cell)
  obtain ⟨back, drop, prior, out, run, ret, step, pc, restore, no, same⟩ :=
    releaseReaderFrom (r := t.regs) (q := registers flags) (s := a) buf ⟨t, h.call, rfl⟩
      ⟨saved, before, fun off lo hi => by
        have := BitVec.toNat_add (child sp) off
        have : (child sp).toNat = 0x7660 := rfl
        rw [mem]
        exact (zone (by omega)).trans (frame off lo hi)⟩
      cell' key' current small loc stk
      (global.trans ((refused.loop 3 (by decide)).trans gp))
      (thread.trans ((refused.loop 4 (by decide)).trans tp)) first last head
  obtain ⟨_, link, _⟩ := h.call
  exact ⟨out, ⟨⟨a, back, path, drop, prior, out, run, ret, step, rfl⟩, pc.trans link,
    no.trans bit, same.trans mem⟩, restore, (drop.image current).trace (run.tail step)⟩

/-- After a failure the verifier releases both stacks and returns zero. -/
theorem Home.finishFailed (h : Home flags pk items empty out) (no : out.regs 10 = 0)
    (small : pk.length ≤ 10000) (nonempty : items ≠ []) (limit : items.length ≤ 1000)
    {last : Items} (stack : MainStack permissions live out.mem sp array capacity last) :
    ∃ result, Finished flags items array capacity last 0 (readLE out.mem 0x4000 4) out result := by
  obtain ⟨truth, test⟩ := h.truth small
  obtain ⟨first, stop, cap⟩ := h.copy.bounds
  obtain ⟨start, path, dest, cursors, mem⟩ :=
    Verify.failedItemWith truth (VerifySequenceFixture.readable (by decide)) (by decide) h.regs no
      first stop cap test
  rw [← h.pc] at path
  have env := h.env
  have copy := h.copy
  rw [← mem] at env copy stack
  obtain ⟨main, drops, pc, leave, held⟩ :=
    AtCopyRelease.drop ⟨dest, cursors⟩ copy nonempty limit env
  rw [← held] at env stack
  obtain ⟨back, drop, before, result, run, ret, step, link, restore, answer, keptMem⟩ :=
    leaveMain env pc leave stack
  refine ⟨result, start, main, back, path, dest, drops, drop,
    ⟨before, result, run, ret, step, rfl⟩, link, restore, answer, ?_, keptMem⟩
  rw [keptMem.read (show Span live 0x4000 4 from kept (by decide)), held, mem]

variable [room : StackRoom]

/-- The refusal leaves both operands and the array in place. -/
theorem Refusal.store (refused : Refusal pk c w)
    (old : SignatureStore c.mem signature key p q (headers room.slots))
    (early : Earlier live [(p, signature), (q, key)]) :
    SignatureStore w.mem signature key p q (headers room.slots) := by
  have own : BtcLean.Impl.ISA.Barrier.Private
      (protect live [(p, signature), (q, key)] (headers room.slots) room.slots)
      signatureBuffer 0x300000 := by
    apply EngineWitness.interval (by decide)
    intro x lo _ taken
    have below := early.belowReader (by simp) room.few x taken
    change 0x4600000 ≤ x.toNat at lo
    omega
  refine old.after (fun i hi => ?_) fun a k span sep => ?_
  · have gap {b : Word} {n : Nat} (safe : DisjointRead b n (sp + 56) 24) := safe.field i 8 hi
    exact refused.reads _ _ (gap (away (by decide))) (gap (away (by decide)))
      (gap (away (by decide))) (gap (away (by decide))) (gap (away (by decide)))
  exact refused.reads _ _ (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide)))
    (sep _ _ (kept (by decide))) (own.apart span) (sep _ _ (kept (by decide)))

/-- From the helper's refusal to the return of VerifyScript. -/
structure Refused (flags : Flags) (items : Items) (signature key : List UInt8) (p q : Word)
    (cap : Nat) (w result : State) : Prop where
  /-- The interpreter fails and the verifier releases both stacks. -/
  path : ∃ out, Failed cap w out ∧
    Finished flags items (headers room.slots) room.slots [(p, signature), (q, key)] 0 23
      out result

/-- A refused encoding gives verdict zero and the DER error. -/
theorem AtLock.refuse (h : AtLock flags sig pk tokens array capacity items t)
    (small : pk.length ≤ 10000) (sized : Sized items) (nonempty : items ≠ [])
    (limit : items.length ≤ 1000) (pos : 0 < cap) (bound : cap ≤ 520) {cursor : Word}
    (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp) 0x6028 0xc0ffee
      (0x10000 + word pk.length) t.regs t.mem [(p, signature), (q, key)] (headers room.slots)
      room.slots (reader cap) cap cursor c index)
    (old : SignatureStore c.mem signature key p q (headers room.slots))
    (early : Earlier live [(p, signature), (q, key)]) (keyed : 0 < key.length)
    (view : WitnessView permissions (memory sig pk) 0x4900 empty)
    (refused : Refusal pk c w) :
    ∃ result, Refused flags items signature key p q cap w result := by
  obtain ⟨out, failed, restore, loaded⟩ := h.fail small pos bound at' refused
  have home := h.home small sized limit at' view
    (fun safe => (congrArg (readLE · _ _) failed.mem).trans (refused.untouched safe))
    failed.pc restore loaded
  have store := KeyHash.store_of_slots (refused.store old early).toSlots
    (by simp [old.signed, keyed])
  have view : MainStack permissions live out.mem sp (headers room.slots) room.slots
      [(p, signature), (q, key)] := by
    rw [failed.mem]
    obtain ⟨bytes, owned, slots⟩ := store.contents
    exact ⟨by simp, store.fits, store.header,
      Eval.Payload.freshPrior slots fun x old => old, owned, bytes⟩
  obtain ⟨result, finished⟩ := home.finishFailed failed.failed small nonempty limit view
  obtain ⟨start, main, back, path, dest, drops, drop, ret, pc, regs, answer, status, held⟩ :=
    finished
  refine ⟨result, ⟨out, failed, start, main, back, path, dest, drops, drop, ret, pc, regs,
    answer, status.trans ?_, held⟩⟩
  rw [failed.mem]
  exact refused.status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
