import BtcLean.Impl.ISA.RV64.VerifyKeyHashSha
import BtcLean.Impl.ISA.RV64.VerifyVectorDigest

/-!
  # The SHA-256 setup with a null vector

  Checked claims:
  * The measured fill retains every header, key bytes and unread script.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Eval.Hash (retained)
open Eval.Payload.Sequence (protectSpan)
open Tokenizer (word)
open VerifySequenceFixture (kept)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same run reaches SHA-256 setup after the linked OP_DUP,
the hash allocation and the fill. The caller can still read the
top key and the hash push, OP_EQUALVERIFY and OP_CHECKSIG. -/
def VectorShaAt (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (t call out back u : State)
    (start : State → Prop) : Prop :=
    let items := [(ptr, signature), (address, key), (fresh, key)]
    BufferAt sig hash signature key ptr address array fresh t call out start ∧
    Tail out back ∧ Published t out back u array ∧
    readLE u.mem (child sp + 208) 8 = 0x10000 + 2 ∧
    readLE u.mem (child sp + 72) 8 = 2 ∧
    Core.ScriptRange u.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) ∧
    Core.Output.Holds u.mem (array + 48) fresh (fresh + word key.length) key ∧
    ∃ r, r 10 = sp + 56 ∧
      Eval.Payload.Sequence.Incoming permissions live u.mem r items array 4

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back u v : State} {start : State → Prop}

/-- The fill and the publication keep all three live entries
and the remaining script for the supplied handler path. -/
theorem BufferAt.beginVectorSha (buffer : BufferAt sig hash signature key ptr address array fresh
    t call out start) (h : VectorInput hash signature key ptr address array fresh t)
    (size : hash.length = 20) :
    ∃ back u, VectorShaAt sig hash signature key ptr address array fresh t call out back u
      start := by
  obtain ⟨back, tail⟩ := buffer.tail
  obtain ⟨u, ready⟩ := buffer.publish tail
  refine ⟨back, u, buffer, tail, ready, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, space,
    _, _, frame, _⟩ := buffer
  obtain ⟨_, _, cursor, count, rest, _, _, _, _, ⟨r, _, dst, _, _, stack⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, mem, _⟩ := ready
  rw [mem]
  have liveStack := Eval.Hash.vectorStorage stack space frame (kept (by decide))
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
