import BtcLean.Impl.ISA.Spend.KeyHash
import BtcLean.Impl.ISA.X86.VerifyUnlockPrefix

/-!
  # The x86-64 legacy key-hash stack at OP_DUP

  Both scriptSig pushes may use any supported length encoding. The
  two payloads need no signature validity or hash match to reach
  this point. The path stops before OP_DUP executes.

  Checked claims:
  * Two complete nonempty pushes reach the standard locking OP_DUP.
  * Both physical vector headers and byte strings match the operands.
  * The next unread byte is OP_HASH160.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop ret array address : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

variable {src endSig : Word} {op : UInt8} {tail program : List UInt8}
  {tokens : List Script.Token} {items : StackItems.Items} {count : Nat}

/-- At the first OP_DUP of a legacy pay-to-public-key-hash script,
the signature bytes occupy the bottom slot and the public key the top.
The remaining locking bytes start at OP_HASH160. -/
theorem reachKeyHashDup {input : TxIn} {coin : Coin} {hash : List UInt8}
    {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (entry : UnlockEntry p live remaining response bias move sp low fs canary src endSig
      data stop r f m input.scriptSig.code.val coin.output.scriptPubKey.code.val [signature, key])
    (table : DupTable p live m bias sp low (r 9)) :
    ∃ array count ptr address v,
      DupPrefix p live response bias move sp low fs canary src endSig data stop
        r f m input.scriptSig.code.val (169 :: 20 :: (hash ++ [136, 172])) array count
          [(ptr, signature.data), (address, key.data)] v ∧
      Output.Holds v.mem array ptr (ptr + word signature.data.length) signature.data ∧
      Output.Holds v.mem (array + 24) address (address + word key.data.length) key.data ∧
      ∀ flags checker, Script.eval flags .base checker 0 input.scriptSig.code.val [] =
        .ok [key.data, signature.data] := by
  obtain ⟨op, tail, sig⟩ := List.exists_cons_of_ne_nil (show input.scriptSig.code.val ≠ []
    from fun nil => by cases seq.nil_iff.mp nil)
  rw [sig] at seq
  have bytes := pk.trans (Spend.keyHashEncoding size)
  obtain ⟨array, count, items, v, path, order, eval⟩ :=
    reachDupPrefix sig bytes seq (seq.pairLength.trans (by decide)) (by simp)
      (by simp [size]) entry table
  obtain ⟨⟨ptr, left⟩, rest, rfl, leftEq, next⟩ := List.map_eq_cons_iff.mp order
  obtain ⟨⟨address, right⟩, last, rfl, rightEq, done⟩ := List.map_eq_cons_iff.mp next
  obtain rfl := List.map_eq_nil_iff.mp done
  change left = signature.data at leftEq
  change right = key.data at rightEq
  subst left right
  refine ⟨array, count, ptr, address, v, path, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, stack, _⟩ := path
  exact ⟨stack.storage.1.head, stack.storage.1.tail.head, eval⟩

end BtcLean.Impl.ISA.X86.Verify
