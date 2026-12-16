import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestLeave

/-!
  # The measured regular hash return

  Each submitted row uses its own scratch. Only one input can
  carry the signing script, so its payload uses the selected choice.

  Checked claims:
  * One trace contains both vectors, both hash calls and the restored checker.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {one two lock tag : Memory} {replies : Fin 3 → Memory} {ready endRows message : State}

/-- The separate selected-script reply occupies the fourth position
between the script length and the sequence. -/
def LegacyScratch.modeInputs (w : LegacyScratch) (j : Nat) : Fin 5 → Memory
  | 0 => w.inputs j 0
  | 1 => w.inputs j 1
  | 2 => w.inputs j 2
  | 3 => w.selected
  | _ => w.inputs j 3

/-- The same state after the initial version write leads through all
regular signing calls to the actual checker continuation. -/
structure LegacyRegularReturn (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (method : UInt8) (size : hash.length = 20)
    (ptr address array : Word) (w : LegacyScratch) (v u t d ctor back call s r y : State) :
    Prop where
  /-- The checked version submission follows the original method decision. -/
  version : ModeWritten method tx i coin hash signature key ptr address array
    v u t d ctor back call w.version s
  /-- Both loops and all three digest calls reach the exact epilogue. -/
  path : ∃ start counted inputs ready outputs written,
    ModeCountWritten method tx i hash signature s start counted (w.inputCount 0) (w.inputCount 1) ∧
    ModeInputsWritten method tx.body i coin hash signature size w.modeInputs counted inputs ∧
    ModeOutputCount method tx.body i coin hash signature size inputs ready
      (w.outputCount 0) (w.outputCount 1) ∧
    ModeOutputsWritten method tx.body i coin hash signature size w.outputs ready outputs ∧
    ModeTrailerWritten method tx.body i coin hash signature size outputs written
      w.lockTime w.method ∧
    ModeDigestWritten method tx i coin hash signature written r w.passes
  /-- The epilogue restores the observed operands to the original checker. -/
  resume : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y (some r)
  /-- No additional memory changes occur in the checked epilogue. -/
  same : y.mem = r.mem

/-- The selected checker and transaction are still readable after
all serializer and digest calls and the final return. -/
theorem LegacyRegularReturn.fields {w : LegacyScratch}
    (h : LegacyRegularReturn tx i coin hash signature key method size ptr address array w
      v u t d ctor back call s r y) :
    Core.CheckerFields y.mem Core.Legacy.checker transaction i coin.output.value.toBitVec ∧
      BodyAt y.mem tx.body := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, result⟩ := h.path
  rw [h.same]
  exact result.source.fields


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
