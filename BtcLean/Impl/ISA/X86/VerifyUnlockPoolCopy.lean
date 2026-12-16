import BtcLean.Impl.ISA.X86.VerifyUnlockPoolRuntime

/-!
  # The x86-64 P2PKH caller after the key duplication

  The concrete service handles the checked OP_DUP calls from
  the actual locking dispatch. The key bytes occur twice, with
  different owners. The next position increment has not yet run.

  Checked claims:
  * The three slots hold the signature and two non-overlapping
    copies of the public key at the linked +723 continuation.
  * The 24 remaining bytes still begin with OP_HASH160.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The concrete verifier reaches the first locking position increment
after duplicating the key, preserving both earlier items in order. -/
def Duplicated (sig hash signature key : List UInt8) : Prop :=
  let m := Split.memory sig (Script.payToPubKeyHashScript hash)
  let rest := 169 :: 20 :: (hash ++ [136, 172])
  ∃ old ptr address v array fresh t,
    DupPrefix permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) data (data + 25) registers .unknown m sig rest old 2
        [(ptr, signature), (address, key)] v ∧
    CopiedKey permissions live respond 0 move sp low 0x6000 0xc0ffee data (data + 25)
      registers m rest signature key old ptr address array fresh v t ∧
    t.pc = coreAMD64EvalScriptBase + 723 ∧
    Core.ScriptRange t.mem (data + 1) (data + 25) rest ∧
    Core.Output.Holds t.mem array ptr (ptr + word signature.length) signature ∧
    Core.Output.Holds t.mem (array + 24) address (address + word key.length) key ∧
    Core.Output.Holds t.mem (array + 48) fresh (fresh + word key.length) key ∧
    DisjointRead address key.length fresh key.length ∧
    ∀ flags checker, Script.eval flags .base checker 0 sig [] = .ok [key, signature]

/-- For a P2PKH output and two nonempty unlocking pushes, the
concrete run places the signature below two independent copies
of the key and leaves the unread OP_HASH160 suffix intact. -/
theorem duplicate {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Duplicated input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨old, count, ptr, address, v, path, _, _, _, _, eval⟩ := reach seq pk size
  have full := path.capacity rfl
  subst count
  have calls := runtime (Split.supply ((Spend.keyHashLength size).le.trans (by decide))) seq path
  obtain ⟨array, fresh, t, copied⟩ := path.copyKey (seq.bounds key (by simp)).2 calls
  refine ⟨old, ptr, address, v, array, fresh, t, path, copied, ?_⟩
  obtain ⟨_, _, _, _, _, _, done, _, stack, view⟩ := copied
  have top := stack.storage.2.1.tail
  exact ⟨done.1, view, stack.storage.1.head, stack.storage.1.tail.head,
    stack.storage.1 2 (by simp), top.head.2.apart (top.tail.span (by simp)), eval⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
