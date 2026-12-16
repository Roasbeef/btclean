import BtcLean.Impl.ISA.RV64.VerifyKeyHashLiteral

/-!
  # The RV64 Core caller after reading the commitment

  Track the selected program through both hash computations and
  the next reader return. The new vector holds the script bytes
  regardless of how they compare to the digest on the stack.

  Checked claims:
  * The reader leaves the cursor on OP_EQUALVERIFY with the actual 20 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)


/-- The same caller reaches the direct push return at +400 with
the selected hash in its allocated vector and two opcodes left. -/
def ReadCommitment (hash signature key : List UInt8) (ptr address array fresh : Word)
    (out u : State) : Prop :=
  (∃ t w, Stacked ptr address array fresh signature key out t ∧
    Continued ptr address array hash signature key t w ∧
    Supply ptr address array signature key w ∧
    LiteralRead ptr address array hash signature key w u) ∧
  u.pc = coreRV64EvalScriptBase + 400 ∧ u.regs 10 = 1 ∧
  readLE u.mem (child sp + 204) 4 = 20 ∧ readLE u.mem (child sp + 208) 8 = 0x10000 + 23 ∧
  Core.Output.Holds u.mem (child sp + 312) (reader 20) (reader 20 + 20) hash

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For every selected P2PKH program and all four independent
scratch memories, GetScriptOp returns the twenty commitment bytes
and leaves the cursor at OP_EQUALVERIFY. -/
theorem readCommitment {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array fresh _ out =>
        ∃ u, ReadCommitment hash signature.data key.data ptr address array fresh out u) := by
  apply HashThrough.continueWith (commitmentSupply seq pk size)
  rintro ptr address array fresh _ out done origin ⟨t, w, stack, cont, supply⟩
  obtain ⟨u, result⟩ := cont.read stack origin done supply size
  have boundary := cont
  obtain ⟨_, _, _, _, _, _, _, _, regs, _⟩ := boundary
  obtain ⟨pc, _, _, ok, opcode, cursor, _, data⟩ := result.2
  rw [regs.1.1] at opcode cursor data
  have width : (Script.Token.mk 20 hash).byteSize = 21 := by
    rw [Script.Token.byteSize, size]
    rfl
  rw [width] at cursor
  change Core.Output.Holds _ _ _ (reader 20 + word hash.length) hash at data
  rw [size] at data
  exact ⟨u, ⟨t, w, stack, cont, supply, result⟩, pc, ok, opcode, cursor, data⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
