import BtcLean.Impl.ISA.RV64.VerifyBackupLock
import BtcLean.Impl.ISA.RV64.VerifyBackupGrow
import BtcLean.Impl.ISA.RV64.EvalPayloadContextLive
import BtcLean.Impl.ISA.RV64.VerifyUnlockFixture

/-!
  # The locking interpreter with the RV64 backup reserved

  The locking program and library targets are restored from the
  verifier's protected reads. The OP_DUP handler inherits the
  original two allocated payloads. All subsequent calls must keep
  the saved stack separate from the active stack.

  Checked claims:
  * The interpreter context extends to include the full saved region.
  * OP_DUP is charged at the linked handler with all signature inputs live.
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

/-- The locking interpreter receives the measured script and copy
library. All calls protect the extra saved stack region. -/
theorem LockCall.context (h : LockCall flags sig (op :: rest) signature key ptr address s)
    (small : (op :: rest).length ≤ 10000) :
    Eval.Payload.Sequence.Context permissions lockLive s.mem s.regs 0 0x5300 (child sp)
      0x6028 0xc0ffee 0x10000 (0x10000 + word (op :: rest).length) (op :: rest) ∧
    ∀ n, Eval.Payload.AppendLibrary permissions lockLive 0 0x5300 (child sp) s.regs s.mem n := by
  have zero := resources flags sig small
  have suf := suffix (sig := sig) small []
  have leg := legacyInputs flags sig small
  have keep := h.keep
  obtain ⟨apart, readable, script⟩ := range small
  have now := leg.loaded (loaded small) frames gaps.write keep
  have init := leg.restore gaps.write zero.reserved.image suf.key.2 (environment small) keep
  have pk := locking (sig := sig) small
  have here := pk.protectedReads gaps.write ⟨kept (by decide), away (by decide), pk.object⟩
    ⟨script, apart, pk.script⟩ (kept (by decide +kernel)) suf.cell keep
  have help := zero.protectedReads init gaps.write (kept (by decide +kernel))
    gaps.inverse gaps.maximum keep
  have lib := fun n => (library small n).protectedReads gaps.write gaps.slot keep
  obtain ⟨_, _, minimal, _⟩ := masks flags
  have ready := setupLockingScript now frames init minimal here readable script
    (kept (by decide +kernel)) (kept (by decide +kernel)) help
    ((tables small).protectedReads gaps.overflow keep) (fun _ _ => lib _) small h.call
  exact ⟨ready.mono moreLive, fun n =>
    (PairLibrary.after (r := registers flags) (lib n) h.call (fun _ _ _ => rfl)).mono moreLive⟩

/-- The measured second call reaches OP_DUP with both original
items and the unread suffix. The inherited ownership excludes
the whole saved stack on either branch. -/
theorem LockCall.enterDup (h : LockCall flags sig (118 :: rest) signature key ptr address s)
    (seq : Spend.PushSequence sig [signature, key]) (small : (118 :: rest).length ≤ 10000) :
    let stop := 0x10000 + word (118 :: rest).length
    ∃ v, CheckedTrace permissions s v ∧
      Eval.Dup.Prefix permissions s.mem s.regs coreRV64EvalScriptBase (child sp)
        0x6028 0xc0ffee 0x10000 stop v ∧
      Eval.Payload.Sequence.Inherited permissions lockLive v.mem s.regs
        [(ptr, signature.data), (address, key.data)] (headers 2) 2 ∧
      Core.ScriptRange v.mem (0x10000 + 1) stop rest ∧
      Eval.SigInputs s.regs (child sp) 0x10000 v := by
  obtain ⟨apart, _, held⟩ := range small
  have suf := suffix (sig := sig) small []
  obtain ⟨v, trace, ⟨state, args⟩, after, unread⟩ :=
    h.stack.enterDup (bias := 0) h.call rfl h.keep (loaded small) frames (environment small)
      (locking small) small (kept (a := regs 11) (by decide)) held
      (away (b := regs 11) (by decide)) apart (kept (by decide +kernel))
      (kept (by decide +kernel)) (resources flags sig small) (legacyInputs flags sig small)
      gaps (dispatch small) suf.key.2 suf.cell true
  obtain ⟨_, un, _⟩ := h.path
  obtain ⟨_, _, _, pushed⟩ := un.path
  have bounds : ∀ b ∈ ([(ptr, signature.data), (address, key.data)] : Items).map Prod.snd,
      b.length ≤ 520 := by
    simp [(seq.bounds signature (by simp)).2, (seq.bounds key (by simp)).2]
  have early := (VerifySequencePool.pairLayout bounded pushed rfl bounds).2.1
  exact ⟨v, trace, state, protectedEntries early (by simp) (by decide) after, unread, args⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
