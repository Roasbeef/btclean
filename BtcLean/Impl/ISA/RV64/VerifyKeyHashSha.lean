import BtcLean.Impl.ISA.RV64.VerifyKeyHashPublish

/-!
  # RV64 Core enters SHA-256 setup with the copied key

  The proof starts from two scriptSig pushes and a selected
  pay-to-public-key-hash output. The verifier and both scripts
  use one allocator and one resolved memset service.

  Checked claims:
  * The linked verifier reaches the context clear with a zeroed
    digest buffer disjoint from the stack and its payloads.
  * The top slot contains the original key. Both other items,
    the unread script, cursor and operation count survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live readable writable)
open Core.SequencePool (reader)
open Eval.Hash (filled published retained)
open Eval.Payload.Sequence (protect protectSpan)
open Tokenizer (word)
open VerifySequenceFixture (kept)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same run reaches SHA-256 setup after the linked OP_DUP,
the hash allocation and the fill. The caller can still read the
top key and the hash push, OP_EQUALVERIFY and OP_CHECKSIG. -/
def ShaAt (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (t call out back u : State)
    (start : State → Prop := AtHashAt sig hash signature key ptr address array fresh) : Prop :=
    let items := [(ptr, signature), (address, key), (fresh, key)]
    BufferAt sig hash signature key ptr address array fresh t call out start ∧
    Tail out back ∧ Published t out back u array ∧
    readLE u.mem (child sp + 208) 8 = 0x10000 + 2 ∧
    readLE u.mem (child sp + 72) 8 = 2 ∧
    Core.ScriptRange u.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) ∧
    Core.Output.Holds u.mem (array + 48) fresh (fresh + word key.length) key ∧
    ∃ r, r 10 = sp + 56 ∧
      Eval.Payload.Sequence.Inherited permissions live u.mem r items array 4

/-- SHA-256 setup is reachable from the selected pair of scripts. -/
def AtSha (sig hash signature key : List UInt8) : Prop :=
  ∃ ptr address array fresh t call out back u,
    ShaAt sig hash signature key ptr address array fresh t call out back u

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back u v : State} {start : State → Prop}

/-- The fill and the publication keep all three live entries
and the remaining script for the supplied handler path. -/
theorem BufferAt.beginSha (buffer : BufferAt sig hash signature key ptr address array fresh
    t call out start) (h : DigestInput hash signature key ptr address array fresh t)
    (size : hash.length = 20) :
    ∃ back u, ShaAt sig hash signature key ptr address array fresh t call out back u start := by
  obtain ⟨back, tail⟩ := buffer.tail
  obtain ⟨u, ready⟩ := buffer.publish tail
  refine ⟨back, u, buffer, tail, ready, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space,
    _, _, frame, _⟩ := buffer
  obtain ⟨_, _, cursor, count, rest, _, _, _, _, ⟨r, _, dst, _, _, stack⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, mem, _⟩ := ready
  rw [mem]
  have liveStack := Eval.Hash.storage stack space frame (kept (by decide))
    (by rw [dst]; exact kept (by decide)) (by rw [dst]; exact away (by decide))
  have third := liveStack.contents.1.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at third
  refine ⟨(retained space frame (protectSpan (kept (by decide))) (away (by decide))).trans cursor,
    (retained space frame (protectSpan (kept (by decide))) (away (by decide))).trans count,
    rest.after ?_, third, r, dst, liveStack⟩
  intro i hi
  have len : (20 :: (hash ++ [136, 172])).length = 23 := by simp [size]
  have fits : i + 1 ≤ 23 := by omega
  have held := kept (a := 0x10000 + 2) (n := 23) (by decide)
  have gap : DisjointRead (child sp + 816#64) 24 (0x10000 + 2) 23 := away (by decide)
  have eq := retained space frame (protectSpan (held.field i 1 fits)) (gap.field i 1 fits)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The concrete caller reaches SHA-256 setup with a zeroed digest
vector, three live stack items and the original unread suffix. -/
theorem beginSha {input : TxIn} {coin : Coin} {signature key : Script.Token} {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    AtSha input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨ptr, address, array, fresh, t, call, out, buffer⟩ := acquire seq pk size
  exact ⟨ptr, address, array, fresh, t, call, out, buffer.beginSha buffer.1.inputs size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
