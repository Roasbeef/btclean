import BtcLean.Impl.ISA.X86.VerifyUnlockPool

/-!
  # The x86-64 P2PKH prefix on the concrete script pair

  Derive all entry and service obligations from the two raw scripts.
  The input data only needs to parse as two nonempty pushes. The claim
  concerns the operand stack before the locking handler runs.

  Checked claims:
  * The first two occupied slots contain the scriptSig payloads.
  * OP_DUP dispatch reaches EvalScript+6656 with OP_HASH160 next.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash : List UInt8} {tokens : List Script.Token}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- This is the exact concrete verifier run to the first handler
of P2PKH, with both item vectors and the unread 24 bytes. -/
def Arrived (sig hash signature key : List UInt8) : Prop :=
  let m := Split.memory sig (Script.payToPubKeyHashScript hash)
  let rest := 169 :: 20 :: (hash ++ [136, 172])
  ∃ array count ptr address v,
    DupPrefix permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) data (data + 25) registers .unknown m sig rest array count
        [(ptr, signature), (address, key)] v ∧
    v.pc = coreAMD64EvalScriptBase + 6656 ∧
    Core.ScriptRange v.mem (data + 1) (data + 25) rest ∧
    Core.Output.Holds v.mem array ptr (ptr + word signature.length) signature ∧
    Core.Output.Holds v.mem (array + 24) address (address + word key.length) key ∧
    ∀ flags checker, Script.eval flags .base checker 0 sig [] = .ok [key, signature]

/-- For a scriptSig with two nonempty pushes and a P2PKH output,
the concrete caller reaches OP_DUP with the key above the signature
and OP_HASH160 next in the locking script. -/
theorem reach {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Arrived input.scriptSig.code.val hash signature.data key.data := by
  have length : coin.output.scriptPubKey.code.val.length = 25 := by
    rw [pk, Spend.keyHashLength size]
  have small := length.le.trans (by decide : 25 ≤ 10000)
  have ready := entry seq (seq.pairLength.trans (by decide)) small (by simp)
  obtain ⟨array, count, ptr, address, v, path, slots⟩ :=
    reachKeyHashDup seq pk size ready (Dup.tableFor small)
  rw [length, pk] at path
  refine ⟨array, count, ptr, address, v, path, ?_, ?_, slots⟩
  · obtain ⟨_, _, _, _, _, _, handler, _⟩ := path
    exact handler.1
  obtain ⟨_, _, _, _, _, _, _, _, _, view⟩ := path
  exact view

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
