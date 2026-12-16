import BtcLean.Impl.ISA.X86.VerifyUnlockSigBound

/-!
  # A reachable x86-64 EvalChecksig call with all arguments bound

  Follow one checked path through the real interpreter calls and
  the four digest replies. On that path a comparison reply always
  exists. The fixture supplies the checker pointer only, so the result
  stops before any checker lookup or signature verdict.

  Checked claims:
  * `reachBoundSigCall` binds every admissible execution at this call.
  * `existsBoundSigCall` exhibits a reached call without reply premises.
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

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching P2PKH input reaches the linked helper with the
original full script range, zero flags, execution-data record,
checker pointer and both unlocking arguments. -/
theorem reachBoundSigCall {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry t,
        BoundSigCall hash signature.data key.data array ptr address target u entry t) := by
  apply HashThrough.extend (reachSigCall seq pk size same)
  intro array ptr address fresh last ctor back call ripemd done fin result fourth write sha ripe _
  rintro ⟨target, invoked, selected, library, choices⟩
  have inputs := selected.prior.inputs (write.inputs sha ripe) size
  refine ⟨target, invoked, selected, library, fun ret reply scratch volatile => ?_⟩
  obtain ⟨abi, out, u, tested, released, entry, t, reached⟩ := choices ret reply scratch volatile
  exact ⟨abi, out, u, tested, released, entry, t, reached.bind inputs size⟩

/-- A comparison continuation has an actual instance. Choose unchanged
scratch bytes at each reached call and a permitted comparison result
for the two operands supplied by that path. -/
theorem ComparedThrough.witness
    {P : Word → Word → Word → Word → State → State → Prop}
    (h : ComparedThrough sig hash signature key P) :
    ∃ array ptr address fresh v u, P array ptr address fresh v u := by
  obtain ⟨array, ptr, address, fresh, last, ctor, back, call, _, write⟩ := h
  obtain ⟨_, fin, _, _, finish⟩ := write call.mem
  obtain ⟨_, _, _, _, _, _, writer, _, _, writeRipe⟩ := finish fin.mem
  obtain ⟨_, final, _, _, finishRipe⟩ := writeRipe writer.mem
  obtain ⟨_, _, _, v, invoked, selected, _, choices⟩ := finishRipe final.mem
  obtain ⟨ret, reply⟩ := selected.possible
  obtain ⟨_, _, u, _, _, reached⟩ := choices ret reply invoked.mem invoked.regs
  exact ⟨array, ptr, address, fresh, v, u, reached⟩

/-- On a matching commitment at least one concrete helper entry
exists, with no hypothesis on any service or runtime response. -/
theorem existsBoundSigCall {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u entry t,
      BoundSigCall hash signature.data key.data array ptr address target u entry t := by
  obtain ⟨array, ptr, address, _, target, u, call⟩ :=
    (reachBoundSigCall seq pk size same).witness
  exact ⟨array, ptr, address, target, u, call⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
