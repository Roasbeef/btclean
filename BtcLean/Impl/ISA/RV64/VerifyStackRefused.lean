import BtcLean.Impl.ISA.RV64.VerifyStackAnswer
import BtcLean.Impl.ISA.RV64.VerifyStackAborted

/-!
  # VerifyScript's answer to a refused signature encoding

  The interpreter fails with both operands still on its stack. The verifier
  releases the saved stack and both operands and returns.

  Checked claims:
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
open Flagged (registers)

set_option maxRecDepth 65536

variable {m heap : Memory} {c t w out : State} {sig pk signature key : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array p q : Word} {capacity index cap : Nat}
  {items : Items} {empty : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]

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

variable [room : StackRoom (BitVec 64)]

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
