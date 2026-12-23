import BtcLean.Impl.ISA.RV64.VerifyBackupEnter
import BtcLean.Impl.ISA.RV64.EvalInitialEnterHash
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyImport
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPreserved

/-!
  # Dispatching HASH160 with an empty public key

  Checked claims:
  * DUP reaches the HASH160 handler with both null keys and the signature.
  * The interpreter retains the P2SH selector and the saved stack through dispatch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
open Eval.Payload.Initial (zeroKeyItems)
variable {r : Nat → Word} {s t : State} {a : Word}
open VerifySequenceFixture (live kept outside)
open VerifyWitness (away fill)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array : Word} {signature : Script.Token}
open SequencePool (reader payload)
open VerifySequenceFixture (regs)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {w : State} {fresh : Word}

/-- The actual second interpreter call and duplicate reach the
hash handler with a charged second opcode, the original arguments
and the unread commitment, equality check and signature check. -/
structure ZeroKeyHashEntry (flags : Flags) (sig hash : List UInt8) (signature : Script.Token)
    (s t : State) : Prop where
  /-- The selected pair enters the locking interpreter. -/
  lock : ZeroKeyLockCall flags sig (118 :: 169 :: 20 :: (hash ++ [136, 172])) signature s
  /-- The linked dispatch starts in the exact state where DUP returned. -/
  path : ∃ w, ZeroKeyDuplicated s hash signature w ∧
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
  stack : Eval.Payload.Sequence.Incoming permissions lockLive t.mem s.regs
    (zeroKeyItems signature.data ++ [(0, [])]) (SequencePool.headers 4) 4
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
theorem ZeroKeyDuplicated.enterHash
    (h : ZeroKeyDuplicated s hash signature w)
    (lock : ZeroKeyLockCall flags sig (118 :: 169 :: 20 :: (hash ++ [136, 172]))
      signature s)
    (size : hash.length = 20) :
    ∃ t, ZeroKeyHashEntry flags sig hash signature s t := by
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
    Eval.Dup.enterVectorHash ctx (by rw [obj]; exact (kept (by decide)).mono moreLive)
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
matching saved stack, including the null key when enabled. -/
theorem ZeroKeyHashEntry.backup
    (h : ZeroKeyHashEntry flags sig hash signature s t)
    (seq : Spend.ZeroKeyPush sig signature op) :
    readLE t.mem (sp + 8) 8 = registers flags 13 &&& 1 ∧
      SavedZeroKey flags t.mem signature.data := by
  obtain ⟨flag, header, store⟩ := backupPreserved h.lock.call h.prior
  exact ⟨flag.trans h.lock.bit,
    h.lock.backup.after (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1 header store⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
