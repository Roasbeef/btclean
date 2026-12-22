import BtcLean.Impl.ISA.RV64.VerifyZeroLock
import BtcLean.Impl.ISA.RV64.VerifyNullHashSelected

/-!
  # The selected RV64 key enters HASH160 after a zero-length signature

  The caller installs the selected input and coin once. OP_DUP acts
  on the key delivered by that caller, and the saved witness and
  transaction refer to the same memory at the hash handler.

  Checked claims:
  * The original key and its distinct duplicate reach HASH160.
  * The witness and checker input survive both selector branches.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open Verify
open BtcLean.Impl.ISA.EvalImages
open SequencePool (headers payload Earlier)
open VerifyWitness (sp away)
open VerifySequenceFixture (frames live bounded kept range regs)
open VerifySequencePool (permissions respond)
open Tokenizer (word)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {key : Script.Token} {hash : List UInt8}

section

variable [supplied : Core.CallerMemory (BitVec 64)] {s : State}
  {sig rest : List UInt8} {flags : Flags}

/-- The measured second call reaches OP_DUP with both original
items and the unread suffix. The inherited ownership excludes
the whole saved stack on either branch. -/
private theorem NullLockCall.enterDupOfBound (h : NullLockCall flags sig (118 :: rest) key s)
    (bound : key.data.length ≤ 520) (small : (118 :: rest).length ≤ 10000) :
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
    (Eval.Payload.Initial.earlierZero bounded).append (by decide) bound
  exact ⟨v, trace, state, protectedIncoming early (by simp) (by decide) after, unread, args⟩

/-- For either P2SH selection the linked handler duplicates the
public key and continues with the signature and both keys intact. -/
private theorem NullLockCall.duplicateOfBounds
    (h : NullLockCall flags sig (118 :: 169 :: 20 :: (hash ++ [136, 172])) key s)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (size : hash.length = 20) :
    ∃ array fresh w, NullDuplicated s hash key array fresh w := by
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  have small := length.le.trans (show 25 ≤ 10000 from by decide)
  obtain ⟨v, trace, state, entries, _, s5, args⟩ := h.enterDupOfBound bounds.2 small
  obtain ⟨pos, bound⟩ := bounds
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

end

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {op : UInt8}

/-- The selected script fields load into the concrete verifier. It
reaches HASH160 with the original witness view and checker memory. -/
theorem zeroHashSelected (flags : Flags) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.ZeroSignaturePush input.scriptSig.code.val op key)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ array fresh s t,
      NullHashEntry (supplied := caller) flags sig hash key array fresh s t ∧
      WitnessView permissions t.mem (s.regs 18) empty ∧
      Tokenizer.Keeps Core.Legacy.region raw t.mem := by
  intro raw empty sig pk r caller
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172]) : List UInt8).length ≤ 10000 :=
    by simp [size]
  have script : pk = 118 :: 169 :: 20 :: (hash ++ [136, 172]) :=
    lock.trans (Spend.keyHashEncoding size)
  have load := entry raw empty flags (seq.length.trans (by decide))
    (show pk.length ≤ 10000 by rw [script]; exact small)
  obtain ⟨_, unlocked⟩ := unlockZero flags seq small
  obtain ⟨s, start⟩ := unlocked.lockOfBounds seq.bounds small
  obtain ⟨array, fresh, _, dup⟩ := start.duplicateOfBounds seq.bounds size
  obtain ⟨t, h⟩ := dup.enterHash start size
  have view := protectedWitness (t := { s with mem := t.mem }) (flags := flags)
    h.copiedReads start.witness (witness raw empty flags sig small).2.2.2
  have prior := protectedTransaction (t := t) (flags := flags) h.copiedReads
  have keep := load.keep
  rw [script] at keep
  exact ⟨load.reads limits selected, array, fresh, s, t, h, view,
    fun a ha => (prior a ha).trans (keep a ha)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
