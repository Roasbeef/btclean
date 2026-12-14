import BtcLean.Impl.ISA.Spend.TxStorage
import BtcLean.Impl.ISA.Spend.TxLimits
import BtcLean.Impl.ISA.Spend.TxRecordArray

/-!
  # Storage for a complete stripped transaction

  The selected input remains at 0x4000 and its script at 0xc000.
  All remaining nested records and scripts lie above the pinned code
  and below the first runtime allocation at 0x4000000. The selected
  slot in the input table is supplied separately by SplitFixture.

  Checked claims:
  * The body, arrays and script pools fit without overlap or wrap.
  * Both record counts and both script byte totals suffice for this layout.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The input table redirects only the selected slot to the original caller record. -/
def inputPtr (i j : Nat) : Word :=
  if i = j then 0x4000 else 0x2800000 + word (96 * j)

/-- Each output has a distinct 32-byte record. -/
def outputPtr (j : Nat) : Word :=
  0x2c00000 + word (32 * j)

/-- The original selected unlocking slice takes precedence over the script pool. -/
def inputScript (body : TxBody) (i j : Nat) : Word :=
  if i = j then 0xc000 else
    scriptPtr 0x3000000 (body.inputs.val.map (fun x => x.scriptSig.code.val)) j

/-- Output script data starts at the sum of all earlier output script lengths. -/
def outputScript (body : TxBody) (j : Nat) : Word :=
  scriptPtr 0x3200000 (body.outputs.val.map (fun x => x.scriptPubKey.code.val)) j

/-- The additional transaction fields include a selected input and all nested records.
The constructor fixture supplies the input table header and overlays the selected slot. -/
def parts (body : TxBody) (i : Nat) (input : TxIn) : List Segment :=
  [.field 0x2000 (body.version.toBitVec.zeroExtend 64),
   .field 0x2020 0x2000000,
   .field 0x2028 (word body.outputs.val.length),
   .field 0x2030 (word body.outputs.val.length),
   .field 0x2038 (body.lockTime.toBitVec.zeroExtend 64),
   TxRecord.selected 0xc000 input,
   slots 0x1000000 body.inputs.val.length (inputPtr i),
   slots 0x2000000 body.outputs.val.length outputPtr,
   TxRecord.inputs (inputScript body i) body.inputs.val,
   TxRecord.outputs (outputScript body) body.outputs.val,
   pool 0x3000000 (body.inputs.val.map (fun x => x.scriptSig.code.val)),
   pool 0x3200000 (body.outputs.val.map (fun x => x.scriptPubKey.code.val))]

/-- The legacy storage used to populate the gaps of the previous caller layout. -/
def fallback (body : TxBody) (i : Nat) (input : TxIn) : Memory :=
  Segment.load (parts body i input)

/-- Each segment fits its assigned space below the runtime allocations. -/
theorem ordered {body : TxBody} (bounds : TxLimits body) (i : Nat) (input : TxIn) :
    Segment.ordered 0 (parts body i input ++ [.field 0x4000000 0]) = true := by
  have ni := bounds.inputs
  have no := bounds.outputs
  have si := bounds.unlocking
  have so := bounds.locking
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [literal, Nat.reducePow, Nat.reduceMod, parts, List.cons_append, List.nil_append,
    Segment.ordered,
    Bool.and_eq_true, decide_eq_true_eq, Segment.field, slots, pool, Segment.image,
    List.size_toArray, List.length_map, List.length_flatten, List.map_map, Function.comp_def,
    show (TxRecord.selected 0xc000 input).start = 0x4000 from rfl,
    show (TxRecord.selected 0xc000 input).size = 96 from rfl,
    show (TxRecord.inputs (inputScript body i) body.inputs.val).start = 0x2800000 from rfl,
    show (TxRecord.inputs (inputScript body i) body.inputs.val).size =
      96 * body.inputs.val.length from rfl,
    show (TxRecord.outputs (outputScript body) body.outputs.val).start = 0x2c00000 from rfl,
    show (TxRecord.outputs (outputScript body) body.outputs.val).size =
      32 * body.outputs.val.length from rfl]
  split_ands <;> first | trivial | omega

end BtcLean.Impl.ISA.Spend.TxFixture
