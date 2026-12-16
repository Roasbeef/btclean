import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerDepth

/-!
  # A malformed matching key leaves a single false stack item

  The original two scriptSig inputs are consumed after the checked
  helper return, in the same run that computed and compared the hash.

  Checked claims:
  * Every prior reply chain reaches the actual +723 position update
    with one empty item, a depth of one and the script exhausted.
  * An explicit witness reaches the same stack and program counter.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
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
variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A malformed key matching the commitment fails the independent
parser and leaves exactly one false item after the linked CHECKSIG
depth check, for all preceding service choices. -/
theorem rejectKeyStack {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    Spend.keyParses key.data = false ∧
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ next,
        AtFalse hash signature.data key.data ptr address array target u next) := by
  obtain ⟨no, checked⟩ := rejectKeyShapeOutput seq pk size same bad
  refine ⟨no, ?_⟩
  apply checked.extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨done, exit⟩
  obtain ⟨_, both⟩ := exit.consume size
  exact both.checked site.prior size

/-- One such response chain reaches +723 with a single empty header
and the original array capacity of four. -/
theorem existsRejectedStack {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    ∃ array ptr address target u next,
      AtFalse hash signature.data key.data ptr address array target u next ∧
      next.pc = coreAMD64EvalScriptBase + 723 ∧
      Core.Output.Header next.mem (sp + 1984#64) array (array + 24) (array + 96#64) ∧
      Core.Output.Header next.mem array 0 0 0 := by
  obtain ⟨array, ptr, address, _, target, u, next, checked⟩ :=
    (rejectKeyStack seq pk size same bad).2.witness
  exact ⟨array, ptr, address, target, u, next, checked, checked.pc, checked.head, checked.item⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
