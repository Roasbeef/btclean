import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputCall

/-!
  # The local blank object

  The size word follows both overlapping vector writes. The amount
  precedes all 32 script bytes, including that size.

  Checked claims:
  * The substitute stores all ones and an inline size of zero.
  * Only the 40-byte local object can differ before the call.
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

/-- A substitute modifies only its local slot. An original output
leaves the same memory untouched. -/
theorem rowHeap_local (m : Memory) (blank : Bool) :
    Scan.Framed m (rowHeap blank m) (hashSP + 512) 40 := by
  intro a k gap
  rw [rowHeap]
  split
  · rw [blankObject]
    have d0 : DisjointRead (hashSP + 512) 8 a k := by
      simpa using gap.storeField 0 8 (by decide)
    have d8 : DisjointRead (hashSP + 520) 8 a k := gap.storeField 8 8 (by decide)
    have d16 : DisjointRead (hashSP + 528) 8 a k := gap.storeField 16 8 (by decide)
    have d20 : DisjointRead (hashSP + 532) 8 a k := gap.storeField 20 8 (by decide)
    have d28 : DisjointRead (hashSP + 540) 8 a k := gap.storeField 28 8 (by decide)
    have d36 : DisjointRead (hashSP + 548) 4 a k := gap.storeField 36 4 (by decide)
    exact (d28.read_store ..).trans ((d20.read_store ..).trans ((d0.read_store ..).trans
      ((d36.read_store ..).trans ((d16.read_store ..).trans (d8.read_store ..)))))
  rfl

/-- The final two vector stores change neither the all-ones amount
nor the inline zero-length marker. -/
theorem blankObject_fields (m : Memory) :
    readLE (rowHeap true m) (hashSP + 512) 8 = -1 ∧
      readLE (rowHeap true m) (hashSP + 548) 4 = 0 := by
  simp only [rowHeap, blankObject, ↓reduceIte]
  have a : DisjointRead (hashSP + 540) 8 (hashSP + 512) 8 :=
    separate (by decide) (by decide) (by decide)
  have b : DisjointRead (hashSP + 532) 8 (hashSP + 512) 8 :=
    separate (by decide) (by decide) (by decide)
  have c : DisjointRead (hashSP + 540) 8 (hashSP + 548) 4 :=
    separate (by decide) (by decide) (by decide)
  have d : DisjointRead (hashSP + 532) 8 (hashSP + 548) 4 :=
    separate (by decide) (by decide) (by decide)
  have e : DisjointRead (hashSP + 512) 8 (hashSP + 548) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [a.read_store, b.read_store, Scan.read_eight, c.read_store, d.read_store, e.read_store]
  refine ⟨rfl, ?_⟩
  rw [← Next.readFour, Btcd.RiscV.readLE_store32]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
