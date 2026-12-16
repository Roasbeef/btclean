import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanStack

/-!
  # EQUALVERIFY on the x86-64 Core key-hash path

  The checked stores leave three occupied slots. Both outcomes
  retain the unlocking pair and unread CHECKSIG. The verifier
  still has both return frames before the interpreter branches.

  Checked claims:
  * Every admitted comparison reply leads to the canonical Boolean
    in slot three and the corresponding decision bit at +18043.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

variable {t : State}

/-- The reached state after publication has the original signature
and key below the canonical result and still points at CHECKSIG. -/
structure BooleanResult (hash signature key : List UInt8) (array ptr address : Word)
    (target u t : State) : Prop where
  /-- The selected allocation path leads to the linked test. -/
  via : ∃ alloc, BooleanPlaced hash signature key array ptr address u alloc t
  /-- Both frames and the verifier's backup survive. -/
  caller : Caller t.mem
  /-- The earlier interpreter and external bytes are preserved. -/
  reads : ComparedReads target.mem t.mem
  /-- The occupied end includes the third vector in both cases. -/
  header : Core.Output.Header t.mem (sp + 1984#64) array (array + 72) (array + 96)
  /-- The older two items remain separately owned in their original storage. -/
  pair : Eval.Payload.Appended permissions live t.mem array 4 [(ptr, signature), (address, key)]
  /-- The top vector represents the actual equality decision. -/
  item : let yes := decide (Hash160.hash160 key = hash)
    Core.Output.Holds t.mem (array + 48) (booleanPtr yes)
      (booleanPtr yes + word yes.toNat) (booleanBytes yes)
  /-- The next opcode is still pending. -/
  rest : Core.ScriptRange t.mem (data + 24) (data + 25) [172]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every legal comparison reaches the R13B test at +18043 with
the canonical Boolean and both unlocking payloads still in memory. -/
theorem placeBoolean {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ t,
        BooleanResult hash signature.data key.data array ptr address target u t) := by
  apply (prepareBoolean seq pk size).extend
  intro array ptr address fresh call result target invoked out u site released
  rintro ⟨alloc, start⟩
  obtain ⟨t, path⟩ := start.place released site.prior size
  obtain ⟨_, _, _, pushed, _, handler⟩ := site.prior.1
  have keep := path.reads released
  refine ⟨t, ⟨alloc, path⟩, path.caller released, keep, path.header released,
    path.pair released, ?_, ?_⟩
  · rw [path.mem]
    exact placedItem _ start.globals pushed.1
  apply handler.rest.after
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  have safe : External (data + 24) 1 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have eq := keep.1 _ _ safe
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
