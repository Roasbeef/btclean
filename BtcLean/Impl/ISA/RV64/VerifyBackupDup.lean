import BtcLean.Impl.ISA.RV64.VerifyBackupPreserved
import BtcLean.Impl.ISA.RV64.EvalDupStep

/-!
  # Duplicating the public key with the RV64 saved stack live

  The main stack starts full. The OP_DUP handler copies the key,
  replaces the main array and releases the temporary. None of these
  operations may claim storage held by the saved stack.

  Checked claims:
  * The checked path returns to the reader with three items in four slots.
  * The new key has separate storage and both saved regions remain protected.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

/-- The actual locking call goes through the charged DUP handler
and returns to the loop with the original key and a distinct copy. -/
structure Duplicated (s : State) (hash : List UInt8) (signature key : Script.Token)
    (ptr address array fresh : Word) (w : State) : Prop where
  /-- Every segment starts in the state reached by the preceding segment. -/
  path : ∃ v, CheckedTrace permissions s v ∧
    Eval.Dup.Step permissions lockLive respond coreRV64EvalScriptBase 0x5300 (child sp)
      (headers 2) address array fresh [(ptr, signature.data), (address, key.data)] key.data v w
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
  stack : Eval.Payload.Sequence.Inherited permissions lockLive w.mem s.regs
    [(ptr, signature.data), (address, key.data), (fresh, key.data)] array 4
  /-- The duplicate has its own buffer. -/
  gap : DisjointRead address key.data.length fresh key.data.length
  /-- The signature inputs still refer to the original call. -/
  args : Eval.SigInputs s.regs (child sp) 0x10000 w

/-- For either P2SH selection the linked handler duplicates the
public key and continues with the signature and both keys intact. -/
theorem LockCall.duplicate
    (h : LockCall flags sig (118 :: 169 :: 20 :: (hash ++ [136, 172])) signature key ptr address s)
    (seq : Spend.PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ array fresh w, Duplicated s hash signature key ptr address array fresh w := by
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  have small := length.le.trans (show 25 ≤ 10000 from by decide)
  obtain ⟨v, trace, state, entries, _, s5, args⟩ := h.enterDup seq small
  obtain ⟨_, un, _⟩ := h.path
  obtain ⟨_, _, _, pushed⟩ := un.path
  obtain ⟨pos, bound⟩ := seq.bounds key (by simp)
  have legal : ∀ b ∈ ([(ptr, signature.data), (address, key.data)] : Items).map Prod.snd,
      b.length ≤ 520 := by
    simp [bound, (seq.bounds signature (by simp)).2]
  have early := (VerifySequencePool.pairLayout bounded pushed rfl legal).2.1
  obtain ⟨ctx, lib⟩ := h.context small
  have pc : s.pc = 0 + coreRV64EvalScriptBase := h.call.1.trans (eval_location 0)
  have entry : (⟨0 + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← pc]
  obtain ⟨array, fresh, w, run, _, _, _, _, _, _, _, unread, stack,
      exit, prior, loop, mask, images, ver, keptArgs⟩ :=
    Eval.Dup.Prefix.step (bias := 0) (response := respond) (i := 1)
      (buf := address) (bytes := key.data) state ctx entries
      rfl (by simp) rfl pos bound (by rw [entry]; exact trace) (lib _)
      (backupServices early rfl pos bound) true
  rw [length] at unread loop
  have own := stack.contents.2.1.tail
  have gap := own.head.2.apart (own.tail.span (ptr := fresh) (bytes := key.data) (by simp))
  exact ⟨array, fresh, w, ⟨v, trace, run⟩, loop, unread, exit, prior, images, mask, stack,
    gap, ver.trans s5, args.after keptArgs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
