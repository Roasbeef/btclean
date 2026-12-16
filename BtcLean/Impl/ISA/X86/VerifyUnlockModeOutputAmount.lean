import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputWrite

/-!
  # Submitting the measured amount

  The amount argument comes from the indexed output field or the
  all-ones immediate. Both pass through the same eight-byte local.

  Checked claims:
  * The original or blank amount agrees with the signing output.
  * The receiver appends exactly the eight measured bytes at +45.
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

open Eval.RowWriter
variable {blank : Bool}

/-- The top-level choice gives exactly the amount of the
independently selected signing output. -/
theorem ModeOutputSource.amount (h : ModeOutputSource method body i coin m)
    (active : j < body.outputs.val.length) :
    rowAmount (substitutes method i j) m j =
      (Core.Legacy.outputValue i j method.toUInt32 body.outputs.val[j]).value.toBitVec := by
  rw [rowAmount, substitutes, Core.Legacy.outputValue]
  split
  · rw [ite_eq_left (of_decide_eq_true (by assumption))]
    rfl
  next no =>
    rw [ite_eq_right (by simpa using no)]
    exact (h.fields.2.output j active).1.1

/-- The linked eight-byte write uses the measured local and
preserves the original branch and SHA receiver on its actual return. -/
theorem ModeRowLive.amount {value : UInt64}
    (h : ModeRowLive method blank body i coin j bytes s)
    (pc : s.pc = coreAMD64OutputWriterBase + 37)
    (receiver : s.regs 7 = s.regs 5) (count : s.regs 2 = 8)
    (copied : readLE s.mem rowSP 8 = value.toBitVec)
    (fits : bytes.length + (Codec.encode value).length < 2 ^ 64)
    (scratch : Memory) :
    let data := Codec.encode value
    ∃ out, RowWrite s out (coreAMD64OutputWriterBase + 45) bytes data scratch ∧
      out.pc = coreAMD64OutputWriterBase + 45 ∧ RowFrame s.mem out.mem ∧
      ModeRowLive method blank body i coin j (bytes ++ data) out := by
  obtain ⟨code, ex⟩ := h.source.images.1
  obtain ⟨_, call, path, step⟩ := Eval.RowWriter.amount (f := s.flags) (fs := s.fsBase)
    code ex h.kept.1 receiver count (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  apply h.write path step (by decide) (readable (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) _ fits scratch
  apply SerializerWord.read64
  have gap : DisjointRead (rowSP - 8) 8 rowSP 8 := separate (by decide) (by decide) (by decide)
  rw [step.2.2.1, gap.read_store]
  exact copied

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
