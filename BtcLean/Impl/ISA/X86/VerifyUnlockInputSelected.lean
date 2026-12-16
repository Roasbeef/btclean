import BtcLean.Impl.ISA.X86.VerifyUnlockInputWalk
import BtcLean.Impl.ISA.X86.VerifyUnlockInputPrefix

/-!
  # The selected outpoint and signing script entry

  The caller walks each preceding input, writes the selected
  outpoint and compares that very record index with the saved one.

  Checked claims:
  * The selected record reaches the script reader with both the
    outpoint prefix and the original checker sources.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open Core.Legacy (inputPrefix)

/-- The run from the count return through the selected outpoint,
including the checked path for every preceding record. -/
structure SelectedPoint (body : TxBody) (i : Nat) (coin : Coin) (input : TxIn)
    (hash signature : List UInt8) (size : hash.length = 20) (s out : State)
    (work : Nat → Fin 4 → Memory) : Prop where
  /-- This is the original input chosen for the checker. -/
  selected : body.inputs.val[i]? = some input
  /-- Each outpoint write and the actual equality branch follow the earlier records. -/
  path : ∃ arm here mid point, CheckedTrace permissions s arm ∧
    arm.pc = coreAMD64SignatureHashBase + 324 ∧ arm.mem = loopFrame s.mem hashSP i ∧
    OtherInputs body i hash signature size work 0 arm i here ∧
    here.pc = coreAMD64SignatureHashBase + 324 ∧
    Core.Sha.Buffered here.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1).take
        ((inputPrefix body 1).length + 41 * i)) ∧
    PointWrites here mid point i (inputBytes body i hash signature size i) input
      (work i 0) (work i 1) ∧ CheckedTrace permissions point out ∧ out.mem = point.mem
  /-- The equality branch enters the script scan. -/
  pc : out.pc = coreAMD64SignatureHashBase + 397
  /-- The later sequence load still addresses the selected input. -/
  offset : readLE out.mem (hashSP + 16) 8 = word (104 * i)
  /-- The caller and accumulated writer survive this branch. -/
  live : InputCursor body i coin hash signature i
    (pointChunk (inputBytes body i hash signature size i) input) out

/-- The count return advances to the selected input's script reader.
When the selected index is zero the preceding interval is empty. -/
theorem CountWritten.selectedPoint
    (h : CountWritten tx i hash signature s start out first second)
    (prior : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back call
      scratch s)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (work : Nat → Fin 4 → Memory) :
    ∃ y, SelectedPoint tx.body i coin input hash signature size out y work := by
  obtain ⟨arm, path, site, heap, live⟩ := h.beginInputs prior limits selected size bound
  have valid := live.source.valid
  have pc : arm.pc = inputSite tx.body 0 := by rw [inputSite, ite_eq_left (by omega), site]
  obtain ⟨here, steps, nextSite, ready⟩ := live.walk size pc (Nat.zero_le i) valid.le
    (fun _ _ prior => Nat.ne_of_gt prior) work
  rw [inputSite, ite_eq_left valid] at nextSite
  obtain ⟨mid, point, writes, cursor⟩ := ready.point size nextSite valid (work i 0) (work i 1)
  obtain ⟨y, check, target, same, offset, current⟩ := cursor.choose writes.pc writes.2.2 valid
  rw [ite_eq_left rfl] at target
  have eq : tx.body.inputs.val[i] = input :=
    Option.some.inj ((List.getElem?_eq_getElem valid).symm.trans selected)
  rw [eq] at writes current
  exact ⟨y, selected, ⟨arm, here, mid, point, path, site, heap, steps, nextSite,
    ready.prefix size le_rfl, writes, check, same⟩, target, offset, current⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
