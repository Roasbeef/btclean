import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashEntry

/-!
  # Reaching HASH160 from the original signature and empty key

  The spent output fixes all 25 locking bytes. The reader has
  consumed OP_DUP and OP_HASH160, leaving the direct push of the
  20-byte hash followed by OP_EQUALVERIFY and OP_CHECKSIG.

  Checked claims:
  * Both P2SH branches reach EvalScript +2564 with opcode 169 and two charges.
  * The original verifier call, three active slots and saved state share one trace.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages

variable {input : TxIn} {coin : Coin} {token : Script.Token} {hash : List UInt8}

/-- The original caller reaches the key-hash handler with the
same signature, key, verifier flags and conditional stack backup. -/
def ZeroKeyAtHash (flags : Script.Flags) (m : Memory) (sig hash signature : List UInt8)
    (s t u v : State) : Prop :=
  let rest := 20 :: (hash ++ [136, 172])
  ZeroKeyThroughDup flags sig (169 :: rest) signature m s t u ∧
    ZeroKeyHashDispatch flags signature rest s u v ∧
    v.pc = coreAMD64EvalScriptBase + 2564 ∧ v.regs 6 = 169 ∧
    readLE v.mem (sp + 184#64) 8 = data + 2 ∧
    (readLE v.mem (sp + 100#64) 4).truncate 32 = 2 ∧
    ScriptRange v.mem (data + 2) (data + 25) rest

/-- Given one signature push, an empty key and a P2PKH output,
either P2SH choice reaches the linked OP_HASH160 handler. -/
theorem enterZeroKeyHash (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ s t u v, ZeroKeyAtHash flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data s t u v := by
  rw [pk, Spend.keyHashEncoding size]
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  have small := length.le.trans (by decide : 25 ≤ 10000)
  obtain ⟨s, t, u, path⟩ := duplicateZeroKey m empty flags seq small
  obtain ⟨v, reached⟩ := path.hash small
  obtain ⟨pc, _, _, _, _, cursor, _, _, _, count, _, _, opcode, _⟩ := reached.entry
  refine ⟨s, t, u, v, path, reached, pc, opcode, cursor, count, ?_⟩
  have view := reached.view
  rw [length] at view
  exact view

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
