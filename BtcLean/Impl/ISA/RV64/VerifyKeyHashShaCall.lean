import BtcLean.Impl.ISA.RV64.VerifyKeyHashConstructor

/-!
  # RV64 key and digest at the SHA-256 call

  The call and its live inputs are witnesses of one run through
  both script bodies. No constructor response is assumed.

  Checked claims:
  * The linked constructor is reached with the selected key
    still present in the third stack slot.
  * The complete digest buffer is zero and its end and capacity
    still match. The remaining locking script is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live readable writable)
open Core.SequencePool (reader)
open Eval.Hash (clearWords published retained)
open Eval.Payload.Sequence (protect protectSpan)
open Tokenizer (word)
open VerifySequenceFixture (kept text)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached constructor retains the interpreter's saved
guard, both older stack items, the copied key and the complete
unread suffix of the locking program. -/
def ConstructorAt (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (t call out back u v : State)
    (start : State → Prop := AtHashAt sig hash signature key ptr address array fresh) : Prop :=
    let items := [(ptr, signature), (address, key), (fresh, key)]
    ShaAt sig hash signature key ptr address array fresh t call out back u start ∧
    AtCtor u v ∧ v.regs 20 = array + 48 ∧
    readLE v.mem 0xd04a98 8 = 0x6028 ∧ readLE v.mem 0x6028 8 = 0xc0ffee ∧
    readLE v.mem (child sp + 208) 8 = 0x10000 + 2 ∧
    readLE v.mem (child sp + 72) 8 = 2 ∧
    Core.ScriptRange v.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) ∧
    Core.Output.Header v.mem (child sp + 816) (reader 20) (reader 20 + 20) (reader 20 + 20) ∧
    (∀ i : Nat, i < 20 → v.mem (reader 20 + word i) = 0) ∧
    Core.Output.Holds v.mem (array + 48) fresh (fresh + word key.length) key ∧
    ∃ r, r 10 = sp + 56 ∧
      Eval.Payload.Sequence.Inherited permissions live v.mem r items array 4

/-- The linked constructor is reachable with the indicated items. -/
def Constructor (sig hash signature key : List UInt8) : Prop :=
  ∃ ptr address array fresh t call out back u v,
    ConstructorAt sig hash signature key ptr address array fresh t call out back u v

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back u v : State} {start : State → Prop}

/-- The first constructor sees the filled output buffer, image,
canary and script from the very same handler invocation. -/
theorem ShaAt.callSha (reached : ShaAt sig hash signature key ptr address array fresh
    t call out back u start) (h : DigestInput hash signature key ptr address array fresh t)
    (size : hash.length = 20) :
    ∃ v, ConstructorAt sig hash signature key ptr address array fresh t call out back u v
      start := by
  have before := reached
  obtain ⟨buffer, _, ready, cursor, count, rest, _, r, dst, stack⟩ := reached
  obtain ⟨v, ctor⟩ := ready.constructorEntry (buffer.helpersFrom size h ready)
  obtain ⟨cell, value⟩ := buffer.canaryFrom h ready ctor
  have atCall := ctor
  obtain ⟨_, _, _, _, _, _, slot, _, _, frame, _⟩ := ctor
  obtain ⟨_, _, _, addr, _, _, header, zero, _⟩ := ready
  have liveStack := stack.afterFrame frame (kept (by decide)) (by rw [dst]; exact away (by decide))
  have keySlot := liveStack.contents.1.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at keySlot
  refine ⟨v, before, atCall,
    slot.trans addr, cell, value, (frame _ _ (away (by decide))).trans cursor,
    (frame _ _ (away (by decide))).trans count, rest.after ?_, header.after ?_, ?_,
    keySlot, r, dst, liveStack⟩
  · intro i hi
    have len : (20 :: (hash ++ [136, 172])).length = 23 := by simp [size]
    rw [len] at hi
    exact frame.byte (away (by decide)) hi
  · intro i hi
    have gap : DisjointRead (child sp + word 1352) 104 (child sp + 816) 24 := away (by decide)
    exact frame _ _ (gap.field i 8 hi)
  intro i hi
  exact (frame.byte (away (by decide)) hi).trans (zero i hi)

/-- From the two pushes and the 20-byte locking hash the actual
interpreter reaches the SHA-256 constructor with all live inputs. -/
theorem callSha {input : TxIn} {coin : Coin} {signature key : Script.Token} {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    Constructor input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨ptr, address, array, fresh, t, call, out, back, u, reached⟩ := beginSha seq pk size
  exact ⟨ptr, address, array, fresh, t, call, out, back, u,
    reached.callSha reached.1.1.inputs size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
