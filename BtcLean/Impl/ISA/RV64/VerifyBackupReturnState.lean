import BtcLean.Impl.ISA.RV64.VerifyBackupDecisionFrame
import BtcLean.Impl.ISA.RV64.VerifyBackupCallerReads

/-!
  # Returning from the flagged locking interpreter on RV64

  The arguments of the locking call include a live flag word. The
  prologues of VerifyScript and EvalScript save different registers.
  Recover both sets from the writes and releases on the same path.

  Checked claims:
  * The locking prologue and DUP preserve the outer save area.
  * The hash and equality handlers preserve both frames and their guard.
  * The saved stack at the branch corresponds to the original P2SH selector.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word}

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open KeyHash (PreservesCaller)

/-- Both return frames, the original locking arguments, saved stack
and guard are still available to the interpreter at this memory. -/
structure ReturnState (flags : Flags) (left right : List UInt8) (s : State) (m : Memory) :
    Prop where
  /-- The verifier invoked the locking interpreter with these arguments. -/
  call : EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 328
    (registers flags 11) 344 s
  /-- The locking interpreter can restore the calling verifier's registers. -/
  inner : ∃ saved, Eval.Saved saved (child sp) 0xc0ffee s.regs ∧
    Verify.Keeps (child sp) 1624 1744 saved m
  /-- The verifier can restore its own caller's registers. -/
  outer : Verify.Saved m sp 0xc0ffee (registers flags)
  /-- The original selector agrees with its spill. -/
  bit : readLE m (sp + 8) 8 = registers flags 13 &&& 1
  /-- The saved vector holds either the original pair or three null pointers. -/
  copy : SavedPair flags m left right
  /-- The linked guard pointer still identifies the thread guard. -/
  cell : readLE m (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028
  /-- Both functions compare with the same guard. -/
  key : readLE m 0x6028 8 = 0xc0ffee

/-- The high register save area keeps its original contents across
the reader, interpreter, active stack and output stores. -/
theorem LockKept.outer (h : LockKept m heap) : Verify.Keeps sp 600 720 m heap := by
  intro off lo hi
  have fit : (sp + off).toNat + 8 ≤ 0x8000 ∧ 0x7f88 ≤ (sp + off).toNat := by
    rw [BitVec.toNat_add, show sp.toNat = 0x7d30 from rfl]
    omega
  refine h.outside ((VerifySequenceFixture.kept (by omega)).mono moreLive) ?_ ?_ ?_
  all_goals
    apply away
    norm_num [child, sp, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_neg]
    omega

/-- Writing the public script error preserves the saved registers,
guard, P2SH selector and both saved stack items when present. -/
theorem ReturnState.status (caller : ReturnState flags left right s m)
    (small : left.length ≤ 520) (size : right.length ≤ 520) (code : Word) :
    ReturnState flags left right s (storeLE 4 m 0x4000 code) := by
  have inner : DisjointRead 0x4000 4 (child sp) 1744 := away (by decide)
  have outer : DisjointRead 0x4000 4 sp 720 := away (by decide)
  have guard : DisjointRead 0x4000 4 0x6028 8 := away (by decide)
  have cell : DisjointRead 0x4000 4 (coreRV64EvalScriptBase + 0x6bba48) 8 := away (by decide)
  obtain ⟨saved, entered, same⟩ := caller.inner
  refine ⟨caller.call, ⟨saved, entered, same.trans ?_⟩, caller.outer.after ?_,
    ((outer.field 8 8 (by decide)).read_store _ _).trans caller.bit,
    caller.copy.after small size ?_ ?_,
    (cell.read_store _ _).trans caller.cell, (guard.read_store _ _).trans caller.key⟩
  · intro off _ hi
    simpa using (inner.field off.toNat 8 hi).read_store m code
  · intro off _ hi
    simpa using (outer.field off.toNat 8 hi).read_store m code
  · have separate : DisjointRead 0x4000 4 (sp + 80) 24 := away (by decide)
    exact fun i n hi => (separate.field i n hi).read_store m code
  have separate : DisjointRead 0x4000 4 backup 3072 := away (by decide)
  exact fun i n hi => (separate.field i n hi).read_store m code

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The prologue, first two opcodes and their output writes preserve
the outer register save area at entry to the hash handler. -/
theorem HashEntry.outer (h : HashEntry flags sig hash signature key ptr address array fresh s t) :
    Verify.Saved t.mem sp 0xc0ffee (registers flags) := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := h.lock.call
  change s.regs 16 = 0x4000 at status
  have outside : Eval.Outside s.regs (sp + 600) 120 := by
    rw [Eval.Outside, data, status]
    exact ⟨away (by decide), away (by decide), fun _ => away (by decide)⟩
  have held : Span lockLive (sp + 600) 120 :=
    (VerifySequenceFixture.kept (by decide)).mono moreLive
  have stack : DisjointRead (s.regs 10) 24 (sp + 600) 120 := by rw [dst]; exact away (by decide)
  apply h.lock.saved.after
  intro off lo hi
  have step := h.prior.field held (away (by decide)) ⟨away (by decide), outside⟩ stack
    (off.toNat - 600) 8 (by omega)
  have point : sp + 600 + word (off.toNat - 600) = sp + off := by
    rw [BitVec.add_assoc, word, show (600 : Word) = BitVec.ofNat 64 600 by rfl,
      ← BitVec.ofNat_add, Nat.add_sub_of_le lo]
    simp
  rw [point] at step
  exact step

/-- The registers saved at entry to each function and the matching
P2SH copy remain available after both releases and the Boolean write. -/
theorem HashEntry.returnState
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (frame : LockKept w.mem v.mem) :
    ReturnState flags signature.data key.data s v.mem := by
  obtain ⟨old, exit⟩ := h.exit
  have kept : PreservesCaller t.mem w.mem := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, same⟩, _⟩ := pub.path
    exact same
  have inner : Verify.Keeps (child sp) 1624 1744 t.mem w.mem := by
    intro off lo hi
    apply kept <;> rw [BitVec.toNat_add, show (child sp).toNat = 0x7660 by decide] <;> omega
  have outer : Verify.Keeps sp 600 720 t.mem w.mem := by
    intro off lo hi
    apply kept <;> rw [BitVec.toNat_add, show sp.toNat = 0x7d30 by decide] <;> omega
  refine ⟨h.lock.call, ⟨old, exit.saved, Verify.Keeps.trans exit.kept (inner.trans frame.inner)⟩,
    h.outer.after (outer.trans frame.outer), frame.bit.trans pub.bit,
    frame.saved pub.saved (seq.bounds signature (by simp)).2 (seq.bounds key (by simp)).2, ?_, ?_⟩
  · exact (frame.external (by decide) (by decide)).trans
      ((kept _ (by decide) (by decide) (by decide)).trans exit.check.2.1)
  · exact (frame.external (by decide) (by decide)).trans
      ((kept _ (by decide) (by decide) (by decide)).trans exit.check.2.2.2.2.2.1)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
