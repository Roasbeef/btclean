import BtcLean.Impl.ISA.RV64.VerifyNullContext
import BtcLean.Impl.ISA.RV64.VerifyBackupDup

/-!
  # Duplicating the RV64 key above a null signature

  Checked claims:
  * DUP copies the original key to a distinct buffer in a four-slot array.
  * Both keys, the null signature and the remaining script survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s : State} {buf : Word}
open VerifySequenceFixture (live bounded)
open SequencePool (headers Earlier)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array ptr : Word} {key : Script.Token}
open SequencePool (payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {v w : State} {fresh : Word}

/-- The actual locking call goes through the charged DUP handler
and returns to the loop with the original key and a distinct copy. -/
structure NullDuplicated (s : State) (hash : List UInt8) (key : Script.Token)
    (array fresh : Word) (w : State) : Prop where
  /-- Every segment starts in the state reached by the preceding segment. -/
  path : ∃ v, CheckedTrace permissions s v ∧
    Eval.Dup.Step permissions lockLive respond coreRV64EvalScriptBase 0x5300 (child sp)
      (headers 2) (payload 1) array fresh [(0, []), (payload 1, key.data)] key.data v w
  /-- The reader resumes after one charged opcode. -/
  loop : Eval.Waiting coreRV64EvalScriptBase (child sp) (0x10000 + 1) (0x10000 + 25)
    1 1 s.regs w
  /-- The next opcode and all following bytes remain unread. -/
  suffix : Core.ScriptRange w.mem (0x10000 + 1) (0x10000 + 25)
    (169 :: 20 :: (hash ++ [136, 172]))
  /-- The interpreter can still restore its caller. -/
  exit : ∃ saved, Eval.ExitFrame permissions saved w.mem coreRV64EvalScriptBase
    (child sp) 0x6028 0xc0ffee s.regs
  /-- Objects outside the writable slots retain their original contents. -/
  prior : Eval.Payload.CopiedReads lockLive s.regs (child sp) s.mem w.mem
  /-- Protected code and tables retain their bytes. -/
  images : Eval.Payload.Sequence.Images permissions lockLive s.mem w.mem
  /-- The next opcode is enabled. -/
  mask : readLE w.mem (child sp + 64) 8 = Eval.enabledMask
  /-- The expanded array owns both original items and the copy. -/
  stack : Eval.Payload.Sequence.Incoming permissions lockLive w.mem s.regs
    [(0, []), (payload 1, key.data), (fresh, key.data)] array 4
  /-- The duplicate has its own buffer. -/
  gap : DisjointRead (payload 1) key.data.length fresh key.data.length
  /-- The signature inputs still refer to the original call. -/
  args : Eval.SigInputs s.regs (child sp) 0x10000 w

/-- For either P2SH selection the linked handler duplicates the
public key and continues with the signature and both keys intact. -/
theorem NullLockCall.duplicate
    (h : NullLockCall flags sig (118 :: 169 :: 20 :: (hash ++ [136, 172])) key s)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20) :
    ∃ array fresh w, NullDuplicated s hash key array fresh w := by
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  have small := length.le.trans (show 25 ≤ 10000 from by decide)
  obtain ⟨v, trace, state, entries, _, s5, args⟩ := h.enterDup seq small
  obtain ⟨pos, bound⟩ := seq.bounds
  have early : Earlier live [(0, []), (payload 1, key.data)] :=
    (Eval.Payload.Initial.earlierZero bounded).append (by decide) bound
  obtain ⟨ctx, lib⟩ := h.context small
  have pc : s.pc = 0 + coreRV64EvalScriptBase := h.call.1.trans (eval_location 0)
  have entry : (⟨0 + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← pc]
  obtain ⟨array, fresh, w, run, _, _, _, _, _, _, _, unread, stack,
      exit, prior, loop, mask, images, ver, keptArgs⟩ :=
    Eval.Dup.Prefix.vectorStep (bias := 0) (response := respond) (i := 1)
      (buf := payload 1) (bytes := key.data) state ctx entries
      rfl (by simp) rfl pos bound (by rw [entry]; exact trace) (lib _)
      (vectorServices early rfl pos bound) true
  rw [length] at unread loop
  have own := stack.contents.2.1.tail
  have gap := (own.head pos).apart (own.tail.span (ptr := fresh) (bytes := key.data) (by simp))
  exact ⟨array, fresh, w, ⟨v, trace, run⟩, loop, unread, exit, prior, images, mask, stack,
    gap, ver.trans s5, args.after keptArgs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
