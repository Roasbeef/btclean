import BtcLean.Impl.ISA.RV64.VerifyKeyHashSupply

/-!
  # The RV64 allocator for the commitment push

  The next reader may use the released digest buffer. The
  fourth stack item uses a separate slot above all retained
  payloads and requires no further array growth.

  Checked claims:
  * The reader can allocate twenty bytes without changing the private depth.
  * After any such read, the existing allocator meets the fourth insertion request.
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
open VerifySequencePool (index)
open Eval.Payload.Sequence (retain protect InsertHeap)

/-- The concrete allocator meets the reader and fourth item
requests for a commitment of twenty bytes. Any reached reader
allocation preserves the depth and uses the separate reader pool. -/
def Supply (ptr address array : Word) (signature key : List UInt8) (w : State)
    (reserved : Word → Prop := live) : Prop :=
  let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
  let keep := protect reserved items array 4
  array = headers 4 ∧ index w.mem = 3 ∧
    Eval.Payload.Runtime permissions keep respond coreRV64EvalScriptBase (child sp) w ∧
    ∀ buf read, Eval.Payload.Allocated permissions keep respond coreRV64EvalScriptBase
        (child sp) buf 20 w read →
      buf = reader 20 ∧ index read.mem = 3 ∧
      InsertHeap permissions (retain reserved items buf 20) respond coreRV64EvalScriptBase
        0x5300 array buf 3 4 20 read

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The stack check leaves the next slot available. The twenty-byte
commitment can be read separately and inserted without growing the
array, with the same counter used by the preceding script. -/
theorem Continued.supply (cont : Continued ptr address array hash signature key t w)
    (run : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Supply ptr address array signature key w := by
  obtain ⟨u, copy, _⟩ := run.1
  obtain ⟨rfl, _, _⟩ := copy.kept
  have early := origin.earlier sa kb
  have tag : index w.mem = 3 := by rw [cont.2.2.1]; exact run.index origin
  refine ⟨rfl, tag, ?_, ?_⟩
  · have room := early.belowReader (by simp) (by decide : 4 ≤ 2000)
    exact VerifySequencePool.allocator (cap := 0) room (by decide) _ _
  intro buf read path
  obtain ⟨eq, same⟩ := VerifySequencePool.readerAddress (n := 20) path (by decide)
  subst buf
  refine ⟨rfl, same.trans tag, ?_⟩
  exact VerifySequencePool.insertion early (by simp) (by decide) (by decide)
    (by decide) (same.trans tag)

/-- Every admitted scratch assignment leaves a real allocator
for the commitment read and its insertion at depth three. -/
theorem commitmentSupply {input : TxIn} {coin : Coin} {signature key : Script.Token}
    {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array fresh _ out =>
        ∃ t w, Stacked ptr address array fresh signature.data key.data out t ∧
          Continued ptr address array hash signature.data key.data t w ∧
          Supply ptr address array signature.data key.data w) := by
  apply HashThrough.continueWith (reachCommitment seq pk size)
  rintro _ _ _ _ _ _ _ origin ⟨t, w, stack, cont⟩
  exact ⟨t, w, stack, cont, cont.supply stack origin (seq.bounds signature (by simp)).2
    (seq.bounds key (by simp)).2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
