import BtcLean.Impl.ISA.X86.VerifyUnlockModeOutputLocal
import BtcLean.Impl.ISA.X86.VerifyUnlockOutputSave

/-!
  # The blank output leaves the caller intact

  The stack object is outside both the nested writer and the SHA
  receiver. The control words and caller stay below or above it.

  Checked claims:
  * The local writes preserve all measured inputs and flags.
  * Each outgoing call keeps the selected return link and saved registers.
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

/-- The linked helper saves its caller's discrete position, byte
displacement, guard and branch-specific return address. -/
def ModeRowSlots (blank : Bool) (m : Memory) (j : Nat) : Prop :=
  readLE m (rowSP + 8) 8 = readLE m 0x6028 8 ∧
  readLE m (rowSP + 24) 8 = word j ∧ readLE m (rowSP + 32) 8 = word (40 * j) ∧
  readLE m (rowSP + 40) 8 = coreAMD64SignatureHashBase + rowResume blank

/-- The nested scratch and SHA object are disjoint from the four saved words. -/
theorem ModeRowSlots.after (h : ModeRowSlots blank m j) (frame : RowFrame m heap) :
    ModeRowSlots blank heap j := by
  unfold RowFrame at frame
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [ModeRowSlots, frame] using h

/-- The helper's four saves keep both links disjoint from the
amount and its caller's loop registers. -/
theorem ModeRowCall.slots (h : ModeRowCall method blank s call j n) :
    let heap := saved call.mem rowSP call.fsBase call.regs
    ModeRowSlots blank heap j ∧ readLE heap rowSP 8 = rowAmount blank s.mem j := by
  obtain ⟨_, _, mem, _, _, amount, _, ⟨bx, bp, _⟩, _, _, _, fs, _⟩ := h
  have frame := rowSavedFrame call
  have d : DisjointRead rowSP 8 (rowSP + 8) 8 := separate (by decide) (by decide) (by decide)
  have e : DisjointRead rowSP 8 (rowSP + 24) 8 := separate (by decide) (by decide) (by decide)
  have f : DisjointRead rowSP 8 (rowSP + 32) 8 := separate (by decide) (by decide) (by decide)
  have g : DisjointRead (rowSP + 8) 8 (rowSP + 24) 8 :=
    separate (by decide) (by decide) (by decide)
  have a : DisjointRead (rowSP + 8) 8 (rowSP + 32) 8 :=
    separate (by decide) (by decide) (by decide)
  have b : DisjointRead (rowSP + 24) 8 (rowSP + 32) 8 :=
    separate (by decide) (by decide) (by decide)
  dsimp only [ModeRowSlots]
  rw [frame 0x6028 8 (separate (by decide) (by decide) (by decide)),
    frame (rowSP + 40) 8 (separate (by decide) (by decide) (by decide))]
  dsimp only [Eval.RowWriter.saved]
  rw [d.read_store, e.read_store, f.read_store, g.read_store, a.read_store, b.read_store,
    Scan.read_eight, Scan.read_eight, Scan.read_eight, Scan.read_eight, fs]
  refine ⟨⟨rfl, bx, bp, ?_⟩, amount⟩
  change readLE call.mem writerLink 8 = _
  rw [mem, Scan.read_eight]


end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
