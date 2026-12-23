import BtcLean.Impl.ISA.RV64.VerifyBackupReturnState
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDecisionFrame

/-!
  # The locking caller with a null key vector

  Checked claims:
  * Every comparison branch retains the verifier and interpreter return frames and saved pair.
  * Publishing the error word preserves the same copy and both sets of saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp away)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {op : UInt8}

variable {m : Memory} {s t v w out call : State} {sig hash right : List UInt8}
  {flags : Flags} {signature : Script.Token}
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open KeyHash (PreservesCaller)

/-- Both return frames, the original locking arguments, saved stack
and guard are still available to the interpreter at this memory. -/
structure ZeroKeyReturnState (flags : Flags) (right : List UInt8) (s : State) (m : Memory) :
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
  copy : SavedZeroKey flags m right
  /-- The linked guard pointer still identifies the thread guard. -/
  cell : readLE m (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028
  /-- Both functions compare with the same guard. -/
  key : readLE m 0x6028 8 = 0xc0ffee

/-- Writing the public script error preserves the saved registers,
guard, P2SH selector and both saved stack items when present. -/
theorem ZeroKeyReturnState.status (caller : ZeroKeyReturnState flags right s m)
    (size : right.length ≤ 520) (code : Word) :
    ZeroKeyReturnState flags right s (storeLE 4 m 0x4000 code) := by
  have inner : DisjointRead 0x4000 4 (child sp) 1744 := away (by decide)
  have outer : DisjointRead 0x4000 4 sp 720 := away (by decide)
  have guard : DisjointRead 0x4000 4 0x6028 8 := away (by decide)
  have cell : DisjointRead 0x4000 4 (coreRV64EvalScriptBase + 0x6bba48) 8 := away (by decide)
  obtain ⟨saved, entered, same⟩ := caller.inner
  refine ⟨caller.call, ⟨saved, entered, same.trans ?_⟩, caller.outer.after ?_,
    ((outer.field 8 8 (by decide)).read_store _ _).trans caller.bit,
    caller.copy.after size ?_ ?_,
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
theorem ZeroKeyHashEntry.outer (h : ZeroKeyHashEntry flags sig hash signature s t) :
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
theorem ZeroKeyHashEntry.returnState
    (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op)
    (pub : ZeroKeyPublished flags hash signature.data s t out w)
    (frame : LockKept w.mem v.mem) :
    ZeroKeyReturnState flags signature.data s v.mem := by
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
    frame.savedZeroKey pub.saved (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1, ?_, ?_⟩
  · exact (frame.external (by decide) (by decide)).trans
      ((kept _ (by decide) (by decide) (by decide)).trans exit.check.2.1)
  · exact (frame.external (by decide) (by decide)).trans
      ((kept _ (by decide) (by decide) (by decide)).trans exit.check.2.2.2.2.2.1)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
