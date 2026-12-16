import BtcLean.Impl.ISA.RV64.VerifyUnlockFixture
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # The RV64 Core verifier at the first P2PKH handler

  Both pushes fit on the existing external page even when each
  carries a four-byte length field. The locking script still has
  24 unread bytes at the entry to OP_DUP.

  Checked claims:
  * The first two slots contain the signature and key in that order.
  * The lock cursor points at OP_HASH160 in the original program.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.ISA.EvalImages
open Tokenizer (word)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked verifier reaches OP_DUP with both original items
in memory, and the independent interpreter puts the key on top. -/
def Arrived (sig hash signature key : List UInt8) : Prop :=
  let rest := 169 :: 20 :: (hash ++ [136, 172])
  ∃ array ptr address v,
    DupPrefix sig rest (Script.Token.readAll sig) [(ptr, signature), (address, key)] array v ∧
    v.pc = coreRV64EvalScriptBase + 4600 ∧
    Core.ScriptRange v.mem (0x10000 + 1) (0x10000 + 25) rest ∧
    Core.Output.Holds v.mem array ptr (ptr + word signature.length) signature ∧
    Core.Output.Holds v.mem (array + 24) address (address + word key.length) key ∧
    ∀ flags checker, Script.eval flags .base checker 0 sig [] = .ok [key, signature]

/-- For a P2PKH output and a scriptSig of two complete nonempty
pushes, the concrete verifier reaches the leading OP_DUP with
the signature below the key and the remaining script intact. -/
theorem reach {input : TxIn} {coin : Coin} {signature key : Script.Token} {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Arrived input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨op, tail, sig⟩ := List.exists_cons_of_ne_nil (show input.scriptSig.code.val ≠ []
    from fun nil => by cases seq.nil_iff.mp nil)
  rw [sig] at seq ⊢
  have length : coin.output.scriptPubKey.code.val.length = 25 := by
    rw [pk, Spend.keyHashLength size]
  rw [pk, Spend.keyHashEncoding size] at length
  obtain ⟨items, array, v, path, order⟩ :=
    reachDupPrefix sig seq (seq.pairLength.trans (by decide)) (by simp)
      (length.le.trans (by decide))
  obtain ⟨⟨ptr, left⟩, rest, rfl, leftEq, next⟩ := List.map_eq_cons_iff.mp order
  obtain ⟨⟨address, right⟩, last, rfl, rightEq, done⟩ := List.map_eq_cons_iff.mp next
  obtain rfl := List.map_eq_nil_iff.mp done
  change left = signature.data at leftEq
  change right = key.data at rightEq
  subst left right
  refine ⟨array, ptr, address, v, ?_, ?_⟩
  · rw [seq.readAll]
    exact path
  obtain ⟨_, _, _, _, _, _, _, eval, _, _, _, _, _, _, _, _, _, state, stack, unread, _⟩ := path
  rw [length] at unread
  exact ⟨state.2.1, unread, stack.contents.1.head, stack.contents.1.tail.head, eval⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
