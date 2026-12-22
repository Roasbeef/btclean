import BtcLean.Impl.ISA.RV64.VerifyBackupImport
import BtcLean.Impl.ISA.RV64.EvalDupEnterHash

/-!
  # The RV64 hash dispatch with the P2SH backup

  The second reader call consumes OP_HASH160. Its table lookup
  and the exact checked return from DUP carry the verifier's own
  flag word to this handler, even when the saved stack is populated.

  Checked claims:
  * The handler starts at +1630 with two charged opcodes and three live items.
  * Both signature inputs and the optional backup survive the next read.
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

/-- The actual second interpreter call and duplicate reach the
hash handler with a charged second opcode, the original arguments
and the unread commitment, equality check and signature check. -/
structure HashEntry (flags : Flags) (sig hash : List UInt8) (signature key : Script.Token)
    (ptr address array fresh : Word) (s t : State) : Prop where
  /-- The selected pair enters the locking interpreter. -/
  lock : LockCall flags sig (118 :: 169 :: 20 :: (hash ++ [136, 172])) signature key ptr address s
  /-- The linked dispatch starts in the exact state where DUP returned. -/
  path : ∃ w, Duplicated s hash signature key ptr address array fresh w ∧
    CheckedTrace permissions w t
  /-- Both opcode registers agree with the handler selected by the checked trace. -/
  target : t.pc = coreRV64EvalScriptBase + 1630 ∧ t.regs 11 = 169 ∧ t.regs 12 = 169
  /-- The loop still uses the locking script and stack. -/
  state : Eval.Payload.Sequence.Registers s.regs (child sp) (0x10000 + 25) 1 t.regs
  /-- The cursor and counts include both opcodes. -/
  reader : readLE t.mem (child sp + 208) 8 = 0x10000 + 2 ∧
    readLE t.mem (child sp + 72) 8 = 2 ∧ readLE t.mem (child sp + 204) 4 = 169
  /-- The next bytes push the expected twenty-byte commitment. -/
  suffix : Core.ScriptRange t.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172]))
  /-- The locking interpreter retains its exit frame. -/
  exit : ∃ saved, Eval.ExitFrame permissions saved t.mem coreRV64EvalScriptBase
    (child sp) 0x6028 0xc0ffee s.regs
  /-- All original entries and the new key are present. -/
  stack : Eval.Payload.Sequence.Inherited permissions lockLive t.mem s.regs
    [(ptr, signature.data), (address, key.data), (fresh, key.data)] array 4
  /-- The interpreter retained all protected reads from the call. -/
  prior : Eval.Payload.CopiedReads lockLive s.regs (child sp) s.mem t.mem
  /-- The minimal-push policy bit stays clear for every consensus word. -/
  fields : Eval.Dup.ReaderFields t.mem (child sp) 0
  /-- The base version, flag word and original checker remain available. -/
  args : Eval.SigInputs s.regs (child sp) 0x10000 t
  /-- The handler has the resolved fill import. -/
  lib : Import permissions t.mem 0 sp (regs 15) fill
  /-- Loaded helper images remain available to the checked continuation. -/
  maps : ∀ {a code}, LoadedText permissions live
    (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172])))
    sp (regs 15) a code → DisjointRead 0x2000 4096 a code.size → Text.Mapped a code t.mem

/-- The linked reader and jump table take the HASH160 branch
from the stack and memory produced by the checked OP_DUP run. -/
theorem Duplicated.enterHash
    (h : Duplicated s hash signature key ptr address array fresh w)
    (lock : LockCall flags sig (118 :: 169 :: 20 :: (hash ++ [136, 172]))
      signature key ptr address s)
    (size : hash.length = 20) :
    ∃ t, HashEntry flags sig hash signature key ptr address array fresh s t := by
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  have small := length.le.trans (show 25 ≤ 10000 from by decide)
  have table := dispatch (sig := sig) small
  obtain ⟨mapped, safe, childGap, _⟩ :=
    table.after (r := registers flags) (by decide) lock.call lock.keep
  have ctx := (lock.context small).1
  rw [length] at ctx
  have dst := lock.call.2.2.1
  have obj : s.regs 11 = regs 11 := lock.call.2.2.2.1
  obtain ⟨saved, exit⟩ := h.exit
  obtain ⟨t, trace, ⟨pc, ver, keptArgs⟩, first, second, state, cursor, charge,
    opcode, frame, current, unread, reads, fields⟩ :=
    Eval.Dup.enterHashKeeping ctx (by rw [obj]; exact (kept (by decide)).mono moreLive)
      (by rw [obj]; exact away (by decide))
      (by rw [dst, obj]; exact away (by decide)) h.loop exit h.prior h.images h.mask h.stack
      h.suffix mapped (table.2.1.1.mono moreLive) childGap safe
      (by rw [dst]; exact away (by decide +kernel)) (VerifySequenceFixture.access (by decide)) true
  rw [lock.call.2.2.2.2.1, (masks flags).2.2.1] at fields
  refine ⟨t, lock, ⟨w, h, trace⟩, ⟨pc, first, second⟩, state, ⟨cursor, charge, opcode⟩,
    unread, ⟨saved, frame⟩, current, reads, fields,
    ⟨ver.trans h.args.1, h.args.2.after keptArgs⟩,
    KeyHash.afterTrace (h.imported lock small) trace, ?_⟩
  intro a code text clear
  obtain ⟨orig, ex, outside, span⟩ := text
  have protectedText := Protected.ofText gaps.write ex span outside
  have before := (Core.SplitScript.frame _ sig).mapped clear orig
  exact trace.mapped (h.images (protectedText.mapped lock.keep before) ex (span.mono moreLive)) ex.2

/-- The hash handler sees both the original P2SH choice and the
matching saved stack, including both saved payloads when enabled. -/
theorem HashEntry.backup
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key]) :
    readLE t.mem (sp + 8) 8 = registers flags 13 &&& 1 ∧
      SavedPair flags t.mem signature.data key.data := by
  obtain ⟨flag, header, store⟩ := backupPreserved h.lock.call h.prior
  exact ⟨flag.trans h.lock.bit, h.lock.backup.after (seq.bounds signature (by simp)).2
    (seq.bounds key (by simp)).2 header store⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
