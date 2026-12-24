import BtcLean.Impl.ISA.RV64.VerifyStackPublish
import BtcLean.Impl.ISA.RV64.VerifyBackupResultExit

/-!
  # The interpreter's return after a final signature check

  OP_CHECKSIG is the last opcode of the locking script. The loop ends, the
  interpreter clears the status word, releases its reader and returns to
  VerifyScript with the decision on the stack.

  Checked claims:
  * The loop ends because the cursor equals the end of the script.
  * The reader's buffer is released with its own size.
  * The caller's registers are restored and the result is success.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (headers payload reader signatureBuffer)
open StackItems (Items)
open Eval.Payload.Sequence (Position)
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable)
open KeyHash (StackRoom ScriptImage DeleteAt baseAway releaseReaderFrom)
open Flagged (registers resultStack resultStack_read)

set_option maxRecDepth 65536

variable {m : Memory} {c t w z : State} {sig pk signature key : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array fresh p q : Word} {capacity count cap index : Nat}
  {items stack : Items} {ok : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The run from the head of the loop `z` to the verifier's next instruction. -/
structure Exited (cap : Nat) (z out : State) : Prop where
  /-- The interpreter leaves its loop, releases the reader and returns. -/
  path : ∃ start back, CheckedTrace permissions z start ∧
    DeleteAt (reader cap) cap (coreRV64EvalScriptBase + 606) start back ∧
    Returns permissions back (· = out)
  /-- Control is at the instruction after the verifier's second call. -/
  pc : out.pc = coreRV64VerifyScriptBase + 328
  /-- The script ran without an error. -/
  success : out.regs 10 = 1
  /-- The status word is clear and nothing else has changed. -/
  mem : out.mem = storeLE 4 z.mem 0x4000 0

variable [room : StackRoom (BitVec 64)]

/-- From the dispatch to the published decision, every read outside scratch
memory, the first slot, the end of the stack and one byte is unchanged. -/
theorem Reply.kept (h : Reply pk ok c w) {a : Word} {k : Nat}
    (low : DisjointRead 0x7000 1648 a k) (count : DisjointRead (child sp + 72) 8 a k)
    (scratch : DisjointRead (child sp + 120) 8 a k) (byte : DisjointRead (child sp + 202) 1 a k)
    (last : DisjointRead (sp + 64) 8 a k) (slot : DisjointRead (headers room.slots) 24 a k)
    (one : DisjointRead (payload 2) 1 a k) (high : DisjointRead signatureBuffer 0x300000 a k) :
    readLE (resultStack ok w.mem) a k = readLE c.mem a k :=
  (resultStack_read ok w.mem slot scratch last one).trans (h.reads a k low count byte high)

/-- The interpreter returns after the last opcode. -/
theorem AtLock.exit (h : AtLock flags sig pk tokens array capacity items t)
    (small : pk.length ≤ 10000)
    (at' : Position permissions lockLive (0 + coreRV64EvalScriptBase) (child sp) 0x6028 0xc0ffee
      (0x10000 + word pk.length) t.regs m stack fresh count (reader cap) cap
      (0x10000 + word pk.length) c index)
    (place : index < 10000) (pos : 0 < cap) (bound : cap ≤ 520)
    (reply : Reply pk ok c w)
    (done : Published signature key p q ok w z) (image : ScriptImage pk z.mem) :
    ∃ out, Exited cap z out ∧ GetOp.Restored t.regs out.regs ∧ ScriptImage pk out.mem := by
  obtain ⟨⟨top, gp, tp, _, _, err⟩, _, idx, active, last⟩ := at'.regs
  have regs : ∀ j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27], z.regs j = c.regs j :=
    fun j hj => (done.loop j hj).trans (reply.loop j hj)
  have zone {a : Word} {k : Nat} (safe : (0x7670 ≤ a.toNat ∧ a.toNat + k ≤ 0x76a8 ∨
      0x76b0 ≤ a.toNat ∧ a.toNat + k ≤ 0x76d8 ∨ 0x76e0 ≤ a.toNat ∧ a.toNat + k ≤ 0x772a ∨
      0x772b ≤ a.toNat ∧ a.toNat + k ≤ 0x7d30)) : readLE z.mem a k = readLE c.mem a k := by
    rw [done.mem]
    have one : (child sp + 72).toNat = 0x76a8 := rfl
    have two : (child sp + 120).toNat = 0x76d8 := rfl
    have three : (child sp + 202).toNat = 0x772a := rfl
    have four : (sp + 64).toNat = 0x7d70 := rfl
    have five : (0x7000 : Word).toNat = 0x7000 := rfl
    have six : (payload 2).toNat = 0x4000800 := rfl
    have seven : signatureBuffer.toNat = 0x4600000 := rfl
    exact reply.kept (away (by omega)) (away (by omega)) (away (by omega)) (away (by omega))
      (away (by omega)) (baseAway (by omega)) (away (by omega)) (away (by omega))
  obtain ⟨code, ex⟩ := image.interpreter small
  have stk := (regs 2 (by decide)).trans top
  have fin := (regs 27 (by decide)).trans last
  have depth : readLE z.mem (child sp + 96) 8 = 0 :=
    (zone (by decide)).trans at'.frame.depth
  have cursor : readLE z.mem (child sp + 208) 8 = 0x10000 + word pk.length :=
    (zone (by decide)).trans at'.cur
  obtain ⟨rs, steps, _, _, same⟩ :=
    Eval.Payload.advancePush (r := z.regs) (regs := z.regs) (suffix := [])
      code ex (by rw [stk]; exact readable (by decide)) (by rw [stk]; decide)
      (fun _ _ => rfl) ((regs 24 (by decide)).trans active) ((regs 23 (by decide)).trans idx) place
      (by rw [stk, depth])
      (by rw [stk, cursor, fin]; exact ⟨by simp, by simp, by simp⟩)
  rw [← done.pc] at steps
  obtain ⟨_, link, _, _, _, _, _, _, status, _⟩ := h.call
  change t.regs 16 = 0x4000 at status
  have output : Eval.Output permissions (child sp) (t.regs 16) 4 := by
    rw [status]
    exact ⟨⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩,
      away (by decide)⟩
  have held (j : Nat) (hj : j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 27])
      (hj' : j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 23, 24, 27]) : rs j = c.regs j :=
    (same j hj).trans (regs j hj')
  obtain ⟨rd, ready, base, global, thread, yes, front, limit⟩ :=
    Eval.successReady code ex (readable (by decide)) (by decide)
      ((zone (by decide)).trans at'.frame.alt) ((zone (by decide)).trans at'.frame.last)
      (fun _ => output) ((held 2 (by decide) (by decide)).trans top)
      ((held 3 (by decide) (by decide)).trans gp) ((held 4 (by decide) (by decide)).trans tp)
      ((held 19 (by decide) (by decide)).trans err)
  rw [Eval.clearError, status, ite_eq_right (by decide)] at ready
  let start := State.mk (coreRV64EvalScriptBase + 538) rd (storeLE 4 z.mem 0x4000 0)
  have trace : CheckedTrace permissions z start := steps.trans ready
  have current := image.trace trace
  have after {a : Word} {k : Nat} (gap : DisjointRead 0x4000 4 a k) :
      readLE start.mem a k = readLE z.mem a k := gap.read_store _ _
  obtain ⟨_, vec⟩ := at'.vector
  have head : Core.Output.Header start.mem (child sp + 312) (reader cap) _
      (reader cap + word cap) := vec.after fun i hi => by
    have gap : DisjointRead 0x4000 4 (child sp + 312) 24 := away (by decide)
    have loc : (child sp + 312 + BitVec.ofNat 64 i).toNat = 0x7798 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (child sp + 312).toNat = 0x7798 := rfl
      omega
    exact (after (gap.field i 8 hi)).trans (zone (by omega))
  obtain ⟨_, cell, _, _, _, guard, _⟩ := at'.frame.check
  obtain ⟨saved, before, frame⟩ := at'.frame.saved
  have far {a : Word} {k : Nat} (safe : 0x6000 ≤ a.toNat ∧ a.toNat + k ≤ 0x7000 ∨
      0x8000 ≤ a.toNat ∧ a.toNat + k ≤ 0x4000000) : readLE start.mem a k = readLE c.mem a k := by
    refine (after (away (by have : (0x4000 : Word).toNat = 0x4000 := rfl; omega))).trans ?_
    rw [done.mem]
    have one : (child sp + 72).toNat = 0x76a8 := rfl
    have two : (child sp + 120).toNat = 0x76d8 := rfl
    have three : (child sp + 202).toNat = 0x772a := rfl
    have four : (sp + 64).toNat = 0x7d70 := rfl
    have five : (0x7000 : Word).toNat = 0x7000 := rfl
    have six : (payload 2).toNat = 0x4000800 := rfl
    have seven : signatureBuffer.toNat = 0x4600000 := rfl
    exact reply.kept (away (by omega)) (away (by omega)) (away (by omega)) (away (by omega))
      (away (by omega)) (baseAway (by omega)) (away (by omega)) (away (by omega))
  have key' := (far (.inl (by decide))).trans guard
  have cell' : readLE start.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 :=
    (far (.inr (by decide))).trans (by simpa using cell)
  have buf : reader cap ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [SequencePool.reader_nat pos bound] at this
    simp at this
  obtain ⟨back, drop, prior, out, run, ret, step, pc, restore, one, mem⟩ :=
    releaseReaderFrom (r := t.regs) (q := registers flags) (s := start) buf ⟨t, h.call, rfl⟩
      ⟨saved, before, fun off lo hi => (after (away (by
          have := BitVec.toNat_add (child sp) off
          have : (child sp).toNat = 0x7660 := rfl
          have : (0x4000 : Word).toNat = 0x4000 := rfl
          omega))).trans ((zone (by
          have := BitVec.toNat_add (child sp) off
          have : (child sp).toNat = 0x7660 := rfl
          omega)).trans (frame off lo hi))⟩
      cell' key' current small rfl base global thread front limit head
  refine ⟨out, ⟨⟨start, back, trace, drop, prior, out, run, ret, step, rfl⟩, pc.trans link,
    one.trans yes, mem⟩, restore, ?_⟩
  exact (drop.image current).trace (run.tail step)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
