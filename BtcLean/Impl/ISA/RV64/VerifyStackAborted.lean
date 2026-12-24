import BtcLean.Impl.ISA.RV64.VerifyStackRefusal
import BtcLean.Impl.ISA.RV64.VerifyBackupDerFailure

/-!
  # The interpreter's return after a refusal

  A refused signature encoding ends the locking script. The interpreter
  releases its reader and returns zero to the verifier.

  Checked claims:
  * Control returns after the verifier's second interpreter call.
  * No memory changes and the caller's registers are restored.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
