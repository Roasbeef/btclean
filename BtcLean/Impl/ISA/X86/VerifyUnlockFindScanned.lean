import BtcLean.Impl.ISA.X86.VerifyUnlockFindComplete

/-!
  # The caller through the complete P2PKH deletion scan

  The concrete witness and the theorem for every earlier response
  reach the same count test. The temporary script contains the
  independent deletion result. Publishing it and returning to
  EvalChecksig are separate steps.

  Checked claims:
  * The scan follows the original matched signature and key pushes.
  * The working script and count are the independent Script values.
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

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same built push and linked scan reach the count test with
the full caller frame and both original objects still available. -/
structure AtFindScan (hash signature key : List UInt8) (ptr address array buffer : Word)
    (v u last s t : State) : Prop where
  /-- The matching caller and linked setup enter the copy loop. -/
  start : AtFindLoop hash signature key ptr address array buffer v u last s
  /-- The checked code and resolved zero-count shifts run to exhaustion. -/
  steps : FindSteps s t
  /-- All reads outside the two scratch regions survive. -/
  reads : FindReads s.mem t.mem
  /-- The exhausted reader leaves the independently deleted bytes and count. -/
  result : FindRead hash signature buffer last.regs 25 0
    (Script.findAndDelete (Script.payToPubKeyHashScript hash) (Script.pushEncoding signature))
    (Spend.keyHashMatches hash signature).length false t

/-- The earlier response choices continue to the actual +895 count
test with the independent result for the selected unlocking pair. -/
theorem reachFindScan {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ data last s t,
        AtFindScan hash signature.data key.data ptr address array data target u last s t) := by
  apply (reachFindTest seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨data, last, s, a, start, copy, test⟩
  have walk : FindWalk hash signature.data data last.regs 0 [] 0 s a :=
    ⟨.single (.inr ⟨0, 0, 0, by decide, by decide, copy⟩), copy.reads (by decide), test⟩
  obtain ⟨t, steps, reads, scan⟩ := walk.complete size (seq.bounds signature (by simp)).2
  exact ⟨data, last, s, t, start, steps, reads, scan⟩

/-- An actual response choice reaches the exhausted scan with
the same signature, key, commitment and token deletion count. -/
theorem existsFindScan {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u data last s t,
      AtFindScan hash signature.data key.data ptr address array data target u last s t := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachFindScan seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
