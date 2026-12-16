import BtcLean.Impl.ISA.X86.VerifyUnlockFindLoop

/-!
  # The first deletion loop on an actual key-hash input

  The complete push builder and search share one checked
  path for every reply admitted by the matching key-hash proof.
  The first deletion cursor points to the start of scriptCode.

  Checked claims:
  * The program and pattern are live and the result is empty at +149.
  * A concrete path exists to this measured loop state.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original builder has returned, the caller has entered
FindAndDelete, and its first copy iteration has not yet consumed
any script bytes. -/
def AtFindLoop (hash signature key : List UInt8) (ptr address array buffer : Word)
    (v u last t : State) : Prop :=
  (∃ a b done, BuiltPush hash signature key ptr address array buffer v u a b done last) ∧
  CheckedTrace permissions last t ∧ Scan.Framed last.mem t.mem findScratch 288 ∧
  FindLoop hash signature buffer last.regs scriptCode scriptCode [] 0 t

/-- The matching two-push spend reaches the first copy iteration on
its actual locking program and the signature's complete encoding. -/
theorem reachFindLoop {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ data last t,
        AtFindLoop hash signature.data key.data ptr address array data target u last t) := by
  apply (reachFindMeasure seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨data, s, b, done, last, first, after, built, measured, objects, saved⟩
  obtain ⟨t, steps, frame, loop⟩ := measured.scan objects saved size
  refine ⟨data, last, t, ⟨s, b, done, built⟩, measured.call.trace.trans
    (measured.trace.trans steps), ?_, loop⟩
  intro a n gap
  exact (frame a n (gap.storeField 0 112 (by decide)) (gap.storeField 120 96 (by decide))).trans
    (measured.kept _ _ (gap.storeField 96 192 (by decide)))

/-- A concrete choice of earlier replies witnesses this same loop
entry, including both scripts and the saved caller. -/
theorem existsFindLoop {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u data last t,
      AtFindLoop hash signature.data key.data ptr address array data target u last t := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachFindLoop seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
