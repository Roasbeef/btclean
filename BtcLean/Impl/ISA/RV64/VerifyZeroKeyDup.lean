import BtcLean.Impl.ISA.RV64.VerifyZeroKeyContext
import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyStep

/-!
  # Duplicating the empty key in the RV64 locking interpreter

  Checked claims:
  * DUP moves the two old slots and appends a third null slot.
  * The program and the original checker arguments survive the move.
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
open Eval.Payload.Initial (zeroKeyItems)
variable {s : State} {buf : Word}
open VerifySequenceFixture (live bounded)
open SequencePool (headers Earlier)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array ptr : Word} {signature : Script.Token}
open SequencePool (payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {v w : State} {fresh : Word}

/-- The actual locking call goes through the charged DUP handler
and returns to the loop with the original null vector and its copy. -/
structure ZeroKeyDuplicated (s : State) (hash : List UInt8) (signature : Script.Token)
    (w : State) : Prop where
  /-- Every segment starts in the state reached by the preceding segment. -/
  path : ∃ v, CheckedTrace permissions s v ∧
    Eval.Dup.EmptyStep lockLive (child sp) (zeroKeyItems signature.data) v w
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
    (zeroKeyItems signature.data ++ [(0, [])]) (SequencePool.headers 4) 4
  /-- The signature inputs still refer to the original call. -/
  args : Eval.SigInputs s.regs (child sp) 0x10000 w

/-- For either P2SH selection the linked handler duplicates the
public key and continues with the signature and both keys intact. -/
theorem ZeroKeyLockCall.duplicate
    (h : ZeroKeyLockCall flags sig (118 :: 169 :: 20 :: (hash ++ [136, 172])) signature s)
    (seq : Spend.ZeroKeyPush sig signature op) (size : hash.length = 20) :
    ∃ w, ZeroKeyDuplicated s hash signature w := by
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  have small := length.le.trans (show 25 ≤ 10000 from by decide)
  obtain ⟨v, trace, state, entries, _, s5, args⟩ := h.enterDup seq small
  have early := zeroKeyEarlier (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1
  have ctx := (h.context small).1
  have pc : s.pc = 0 + coreRV64EvalScriptBase := h.call.1.trans (eval_location 0)
  have entry : (⟨coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by
    change s.pc = coreRV64EvalScriptBase at pc
    rw [← pc]
  obtain ⟨w, run, loop, mask, unread, stack, exit, prior, images, ver, keptArgs⟩ :=
    Eval.Dup.Prefix.emptyStep state ctx entries rfl rfl (by rw [entry]; exact trace)
      (by
        intro t
        have bound : (zeroKeyItems signature.data).length ≤ 1000 := by simp [zeroKeyItems]
        have header := (VerifySequencePool.growReserved bound
          (retainBackup early (by decide : 0 ≤ 520))
          (backupGrowth early bound (by decide)) (by decide : 0 ≤ 520) (child sp) t).1
        rw [Eval.Payload.Initial.retainNull] at header
        exact header)
  rw [length] at unread loop
  exact ⟨w, ⟨v, trace, run⟩, loop, unread, exit, prior, images, mask, stack,
    ver.trans s5, args.after keptArgs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
