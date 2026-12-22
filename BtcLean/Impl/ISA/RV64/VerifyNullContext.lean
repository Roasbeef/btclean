import BtcLean.Impl.ISA.RV64.VerifyNullLock
import BtcLean.Impl.ISA.RV64.VerifyNullServices
import BtcLean.Impl.ISA.RV64.VerifyBackupContext

/-!
  # The RV64 locking interpreter with the saved null signature

  Checked claims:
  * The first locking opcode receives the same mixed stack on both branches.
  * The key and all original code and library inputs are outside the backup.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {r : Nat → Word} {s : State} {a : Word} {n : Nat}
open VerifySequenceFixture (frames live bounded kept)
open VerifyWitness (away)
open SequencePool (headers Earlier)
open BtcLean.Script (Flags)
variable {sig pk : List UInt8} {flags : Flags} {key : Script.Token}
open SequencePool (payload)
open VerifySequenceFixture (range regs)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}

/-- The locking interpreter receives the measured script and copy
library. All calls protect the extra saved stack region. -/
theorem NullLockCall.context (h : NullLockCall flags sig (op :: rest) key s)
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
theorem NullLockCall.enterDup (h : NullLockCall flags sig (118 :: rest) key s)
    (seq : Spend.EmptySignaturePush sig key) (small : (118 :: rest).length ≤ 10000) :
    let stop := 0x10000 + word (118 :: rest).length
    ∃ v, CheckedTrace permissions s v ∧
      Eval.Dup.Prefix permissions s.mem s.regs coreRV64EvalScriptBase (child sp)
        0x6028 0xc0ffee 0x10000 stop v ∧
      Eval.Payload.Sequence.Incoming permissions lockLive v.mem s.regs
        [(0, []), (payload 1, key.data)] (headers 2) 2 ∧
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
  have early : Earlier live [(0, []), (payload 1, key.data)] :=
    (Eval.Payload.Initial.earlierZero bounded).append (by decide) seq.bounds.2
  exact ⟨v, trace, state, protectedIncoming early (by simp) (by decide) after, unread, args⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
