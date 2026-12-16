import BtcLean.Impl.ISA.X86.VerifyUnlockPoolCopy
import BtcLean.Impl.ISA.X86.VerifyUnlockHash

/-!
  # The concrete x86-64 Core OP_HASH160 entry

  The loader and deterministic runtime used for OP_DUP also
  cover the next reader call and linked dispatch-table access.

  Checked claims:
  * A signature and public key pushed by the selected scriptSig
    reach the hash handler at +2564 after a checked duplication.
  * The signature, two copies of the key and the remaining 23 bytes
    are available before the hash implementation executes.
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

/-- The original caller reaches the handler with both operations
charged, three live payloads and an unread digest push. -/
def AtHash (sig hash signature key : List UInt8) : Prop :=
  let m := Split.memory sig (Script.payToPubKeyHashScript hash)
  let rest := 20 :: (hash ++ [136, 172])
  ∃ old ptr address v array fresh t u,
    DupPrefix permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) data (data + 25) registers .unknown m sig (169 :: rest) old 2
        [(ptr, signature), (address, key)] v ∧
    CopiedKey permissions live respond 0 move sp low 0x6000 0xc0ffee data (data + 25)
      registers m (169 :: rest) signature key old ptr address array fresh v t ∧
    CheckedTrace permissions t u ∧
    HashEntry permissions live 0 sp low 0x6000 0xc0ffee data (data + 25)
      registers m rest signature key old ptr address array fresh v t u ∧
    u.pc = coreAMD64EvalScriptBase + 2564 ∧ u.regs 6 = 169 ∧
    readLE u.mem (sp + 184#64) 8 = data + 2 ∧
    (readLE u.mem (sp + 100#64) 4).truncate 32 = 2 ∧
    Core.ScriptRange u.mem (data + 2) (data + 25) rest ∧
    Core.Output.Header u.mem (sp + 1984) array (array + 72) (array + 96) ∧
    Core.Output.Holds u.mem array ptr (ptr + word signature.length) signature ∧
    Core.Output.Holds u.mem (array + 24) address (address + word key.length) key ∧
    Core.Output.Holds u.mem (array + 48) fresh (fresh + word key.length) key ∧
    DisjointRead address key.length fresh key.length ∧
    ∀ flags checker, Script.eval flags .base checker 0 sig [] = .ok [key, signature]

/-- On a two-push scriptSig and the exact P2PKH locking bytes, the
linked verifier dispatches OP_HASH160 with an intact key copy. -/
theorem enterHash {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    AtHash input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨old, ptr, address, v, array, fresh, t, path, copy, _, _, _, _, _, gap, eval⟩ :=
    duplicate seq pk size
  have obj : Protected live low sp (registers 9) (registers 6) 32 :=
    ⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩
  have table := Dup.tableFor (sig := input.scriptSig.code.val)
    ((Spend.keyHashLength size).le.trans (by decide))
  obtain ⟨_, u, run, entry⟩ := copy.hashEntry obj table (readable (by decide))
  refine ⟨old, ptr, address, v, array, fresh, t, u, path, copy, run, entry, ?_⟩
  obtain ⟨_, _, _, entered, stack, view⟩ := entry
  obtain ⟨pc, _, _, _, _, cursor, _, _, _, count, _, _, opcode, _⟩ := entered
  exact ⟨pc, opcode, cursor, count, view, stack.header, stack.storage.1.head,
    stack.storage.1.tail.head, stack.storage.1 2 (by simp), gap, eval⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
