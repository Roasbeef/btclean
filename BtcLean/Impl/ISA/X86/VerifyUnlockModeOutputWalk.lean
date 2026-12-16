import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputRow

/-!
  # Iterating over the effective outputs

  Each output chooses its own private writer scratch, and the
  returned state feeds the next measured row.

  Checked claims:
  * Each prefix has a checked trace and retains the original caller fields.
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

/-- A linked chain of effective output iterations with independent
scratch choices for the four possible Write calls per row. -/
inductive ModeOutputTrace (method : UInt8) (body : TxBody) (i : Nat) (hash signature : List UInt8)
    (size : hash.length = 20)
    (work : Nat → Fin 4 → Memory) (s : State) :
    Nat → State → Type where
  /-- The empty prefix makes no writer calls. -/
  | start : ModeOutputTrace method body i hash signature size work s 0 s
  /-- Each reached row supplies the next state of the walk. -/
  | step {j : Nat} {mid out : State} :
      ModeOutputTrace method body i hash signature size work s j mid →
      j < Core.Legacy.outputCount body i method.toUInt32 →
      ModeOutputRow method body i mid out j
        (modeOutputBytes method body i hash signature size j) (work j) →
      ModeOutputTrace method body i hash signature size work s (j + 1) out

/-- Every bounded prefix has a finite trace and leaves the next exact
signing prefix in the receiver. Only the established frame
may change. -/
theorem ModeOutputPosition.walk
    (h : ModeOutputPosition method body i coin hash signature size 0 s)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (bound : n ≤ Core.Legacy.outputCount body i method.toUInt32) (work : Nat → Fin 4 → Memory) :
    ∃ out, Nonempty (ModeOutputTrace method body i hash signature size work s n out) ∧
      Scan.Framed s.mem out.mem (scratchAt (countLink true)) 4944 ∧
      ModeOutputPosition method body i coin hash signature size n out := by
  induction n with
  | zero => exact ⟨s, ⟨.start⟩, fun _ _ _ => rfl, h⟩
  | succ j ih =>
    obtain ⟨mid, ⟨prior⟩, frame, live⟩ := ih (by omega)
    obtain ⟨out, row, step, next⟩ := live.write regular bound (work j)
    exact ⟨out, ⟨.step prior bound row⟩,
      fun a b gap => (step a b gap).trans (frame a b gap), next⟩


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
