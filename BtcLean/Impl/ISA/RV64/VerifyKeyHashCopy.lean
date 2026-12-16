import BtcLean.Impl.ISA.RV64.VerifyKeyHashContext

/-!
  # The two-push RV64 Core caller after OP_DUP

  The second unlocking push fills the first two slots, so the
  leading locking opcode must grow the array. The concrete pool
  supplies each allocation, copy and release at its reached call.

  Checked claims:
  * VerifyScript reaches the next iteration with the original
    signature and two independently owned copies of the key.
  * The four saved arguments and s5 survive the stack growth.
  * The 24 remaining script bytes still begin with OP_HASH160.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept bounded)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The resumed iteration retains the verifier's second call,
its protected inputs and the actual heap containing all slots. -/
def Ready (sig hash : List UInt8) (items : Core.StackItems.Items)
    (array : Word) (w : State) : Prop :=
  let pk := 118 :: 169 :: 20 :: (hash ++ [136, 172])
  ∃ u saved,
    EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 u ∧
    (∀ a k, Protected live sp low (regs 15) a k →
      readLE u.mem a k = readLE (memory sig pk) a k) ∧
    Verify.Saved u.mem sp 0xc0ffee regs ∧ Verify.EmptyCopy u.mem sp ∧
    readLE u.mem (sp + 8) 8 = 0 ∧
    Eval.Waiting coreRV64EvalScriptBase (child sp) (0x10000 + 1) (0x10000 + 25) 1 1 u.regs w ∧
    Eval.ExitFrame permissions saved w.mem coreRV64EvalScriptBase (child sp)
      0x6028 0xc0ffee u.regs ∧
    Eval.Payload.CopiedReads live u.regs (child sp) u.mem w.mem ∧
    Eval.Payload.Sequence.Images permissions live u.mem w.mem ∧
    readLE w.mem (child sp + 64) 8 = Eval.enabledMask ∧
    Eval.Payload.Sequence.Inherited permissions live w.mem u.regs items array 4 ∧
    Eval.SigInputs u.regs (child sp) 0x10000 w

/-- The original verifier call reaches the second iteration with
a new four-slot array. Its two keys occupy separate buffers. -/
def Duplicated (sig hash signature key : List UInt8) : Prop :=
  let rest := 169 :: 20 :: (hash ++ [136, 172])
  ∃ old ptr address v array fresh w,
    DupPrefix sig rest (Script.Token.readAll sig) [(ptr, signature), (address, key)] old v ∧
    Eval.Dup.Step permissions live respond coreRV64EvalScriptBase 0x5300 (child sp)
      old address array fresh [(ptr, signature), (address, key)] key v w ∧
    w.pc = coreRV64EvalScriptBase + 372 ∧ w.regs 23 = word 1 ∧
    readLE w.mem (child sp + 208) 8 = 0x10000 + 1 ∧
    readLE w.mem (child sp + 72) 8 = 1 ∧
    Core.ScriptRange w.mem (0x10000 + 1) (0x10000 + 25) rest ∧
    Core.Output.Header w.mem (sp + 56) array (array + 72) (array + 96) ∧
    Core.Output.Holds w.mem array ptr (ptr + word signature.length) signature ∧
    Core.Output.Holds w.mem (array + 24) address (address + word key.length) key ∧
    Core.Output.Holds w.mem (array + 48) fresh (fresh + word key.length) key ∧
    DisjointRead address key.length fresh key.length ∧
    Ready sig hash [(ptr, signature), (address, key), (fresh, key)] array w ∧
    ∀ flags checker, Script.eval flags .base checker 0 sig [] = .ok [key, signature]

/-- The two original pushes and the P2PKH locking bytes suffice
for the linked verifier to duplicate the key and continue with
OP_HASH160 unread and the locking signature inputs intact. -/
theorem duplicate {input : TxIn} {coin : Coin} {signature key : Script.Token} {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Duplicated input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨old, ptr, address, v, path, _, _, _, _, eval⟩ := reach seq pk size
  have before := path
  obtain ⟨s, t, u, capacity, _, _, pushed, _, _, call, _, bit, empty, caller, _, keep,
    trace, state, entries, _, s5, args⟩ := path
  obtain ⟨pos, bound⟩ := seq.bounds key (by simp)
  have legal : ∀ b ∈ ([(ptr, signature.data), (address, key.data)] : Core.StackItems.Items).map
      Prod.snd, b.length ≤ 520 := by simp [bound, (seq.bounds signature (by simp)).2]
  obtain ⟨rfl, early, slot⟩ := VerifySequencePool.pairLayout bounded pushed rfl legal
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  obtain ⟨ctx, lib⟩ := lockingContext (length.le.trans (by decide)) call keep
  have pc : u.pc = 0 + coreRV64EvalScriptBase := call.1.trans (eval_location 0)
  have entry : (⟨0 + coreRV64EvalScriptBase, u.regs, u.mem⟩ : State) = u := by
    rw [← pc]
  obtain ⟨array, fresh, w, run, next, _, _, index, _, cursor, count, suffix, stack,
    ⟨saved, exit⟩, prior, loop, mask, images, ver, keptArgs⟩ :=
    Eval.Dup.Prefix.step (bias := 0) (response := respond) (i := 1)
      (buf := address) (bytes := key.data) state ctx entries
      rfl (by simp) rfl pos bound (by rw [entry]; exact trace) (lib _)
      (VerifySequencePool.pairServices early rfl slot pos bound) true
  rw [length] at suffix loop
  have header := stack.header
  rw [call.2.2.1] at header
  have slots := stack.contents.1
  have own := stack.contents.2.1.tail
  have gap := own.head.2.apart (own.tail.span (ptr := fresh) (bytes := key.data) (by simp))
  have third := slots.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at third
  exact ⟨old, ptr, address, v, array, fresh, w, before, run, next, index, cursor, count,
    suffix, header, slots.head, slots.tail.head, third, gap,
    ⟨u, saved, call, keep, caller, empty, bit, loop, exit, prior, images, mask, stack,
      ver.trans s5, args.after keptArgs⟩, eval⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
