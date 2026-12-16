import BtcLean.Impl.ISA.X86.VerifyUnlockModeWalk
import BtcLean.Impl.ISA.X86.VerifyUnlockModeIsolated

/-!
  # The complete effective input vector

  The single first step initializes the count and selected offset.
  A separate choice of scratch applies to every writer call in the loop.

  Checked claims:
  * The caller reaches the output branch at +960 with the independent input prefix.
  * The complete traversal preserves reads outside its stack and writer.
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


/-- The measured vector start, every row, and the actual terminal
cursor belong to one execution. -/
structure ModeInputsWritten (method : UInt8) (body : TxBody) (i : Nat) (coin : Coin)
    (hash signature : List UInt8) (size : hash.length = 20)
    (choices : Nat → Fin 5 → Memory) (s out : State) : Prop where
  /-- The first loop registers and all rows follow the count return. -/
  path : ∃ y, CheckedTrace permissions s y ∧ y.pc = coreAMD64SignatureHashBase + 324 ∧
    y.mem = loopFrame (countReady s.mem hashSP method) hashSP i ∧
    readLE y.mem (hashSP + 72) 8 = word (104 * i) ∧
    ModeRows method body i hash signature size 0 (inputCount body method.toUInt32) choices y out
  /-- Only the exhausted path reaches the output branch. -/
  pc : out.pc = coreAMD64SignatureHashBase + 960
  /-- The cursor retains the original transaction and the measured bytes. -/
  live : ModeCursor method body i coin hash signature (inputCount body method.toUInt32)
    (modeBytes method body i hash signature size (inputCount body method.toUInt32)) out

/-- The initial stores and all rows stay inside the extended hash frame. -/
theorem ModeInputsWritten.frame {choices : Nat → Fin 5 → Memory} {size : hash.length = 20}
    (h : ModeInputsWritten method body i coin hash signature size choices s out) :
    Scan.Framed s.mem out.mem (scratchAt compactLink) 4896 := by
  obtain ⟨y, _, _, mem, _, run⟩ := h.path
  intro a k gap
  have slot : DisjointRead (hashSP + 32) 8 a k := gap.storeField 4200 8 (by decide)
  have offset : DisjointRead (hashSP + 72) 8 a k := gap.storeField 4240 8 (by decide)
  rw [run.frame.span _ _ gap, mem, loopFrame, slot.read_store, offset.read_store, countReady]
  split
  · have ctl : DisjointRead (hashSP + 28) 4 a k := gap.storeField 4196 4 (by decide)
    exact ctl.read_store ..
  rfl

/-- Every measured count return leads to exactly the effective input
vector for every choice of the writer's private scratch. -/
theorem ModeCountWritten.writeInputs
    (h : ModeCountWritten method tx i hash signature s start out first second)
    (prior : ModeWritten method tx i coin hash signature key ptr address array
      v u t d ctor back call scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (choices : Nat → Fin 5 → Memory) :
    ∃ finish, ModeInputsWritten method tx.body i coin hash signature size choices out finish := by
  obtain ⟨y, path, site, mem, offset, ready⟩ := h.beginInputs prior limits selected size bound
  have count := selectedInput_valid ready.source.valid method.toUInt32
  have pos : InputAt tx.body 0 method y := by
    rw [InputAt, ite_eq_left (Nat.zero_lt_of_lt count)]
    exact .inl site
  obtain ⟨finish, run, dst, cursor⟩ :=
    ready.walk size pos (fun _ _ => offset) (Nat.zero_add _).le choices
  rw [Nat.zero_add, InputAt, ite_eq_right (Nat.lt_irrefl _)] at dst
  rw [Nat.zero_add] at cursor
  exact ⟨finish, ⟨y, path, site, mem, offset, run⟩, dst, cursor⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
