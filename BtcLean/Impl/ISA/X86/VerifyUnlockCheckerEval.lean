import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerInterpreter

/-!
  # The malformed key returns an empty item to VerifyScript

  The script commitment matches and the key shape fails.
  The distinction between execution status and stack truth
  persists through the actual interpreter RET.

  Checked claims:
  * `rejectKeyEval` proves the independent parser result and
    the locking interpreter return for every admitted response.
  * `existsRejectedEval` exhibits a reached return state.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {next : State} {a : Word}
variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching malformed key fails the parser and returns an
empty vector to the verifier on every admitted response path. -/
theorem rejectKeyEval {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    Spend.keyParses key.data = false ∧
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ t,
        FalseEval hash signature.data key.data ptr address array target u t) := by
  obtain ⟨no, checked⟩ := rejectKeyStack seq pk size same bad
  refine ⟨no, ?_⟩
  apply checked.extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨next, exit⟩
  exact exit.exit size

/-- A concrete locking interpreter RET reaches VerifyScript +523
with successful status and the single null header. -/
theorem existsRejectedEval {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    ∃ array ptr address target u t,
      FalseEval hash signature.data key.data ptr address array target u t ∧
      t.pc = coreAMD64VerifyScriptBase + 523 ∧ t.regs 0 = 1 ∧
      (readLE t.mem (registers 9) 4).truncate 32 = 0 ∧
      Core.Output.Header t.mem array 0 0 0 := by
  obtain ⟨array, ptr, address, _, target, u, t, checked⟩ :=
    (rejectKeyEval seq pk size same bad).2.witness
  exact ⟨array, ptr, address, target, u, t, checked, checked.pc, checked.yes,
    checked.ok, checked.item⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
