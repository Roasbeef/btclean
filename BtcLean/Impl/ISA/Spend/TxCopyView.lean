import BtcLean.Impl.ISA.Spend.TxCopyFields
import BtcLean.Impl.ISA.Spend.TxView

/-!
  # Looking up a record in a copied transaction

  Checked claims:
  * Each completed input slot points to its own record with the
    original outpoint, script header, nil witness and sequence.
  * Each completed output slot points to its own amount and script header.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open TxFixture

variable {source m : Memory} {slot : Nat → Word} {table rows base : Word}
  {n i j stride : Nat} {body : TxBody}

/-- Each row in a completed prefix is a copy of the source at its own index. -/
theorem Prefix.record (done : Prefix source slot table rows stride n m) (lt : j < n) :
    Record source m (slot j) (rows + word (stride * j)) stride := (done j lt).2

/-- Looking up a copied input recovers the fields at the same original
position, including the separate selected input. -/
theorem Prefix.input (done : Prefix source (inputPtr i) table rows 96 n m)
    (tx : BodyAt source base i body) (lt : j < n) (valid : j < body.inputs.val.length) :
    readLE m (table + word (8 * j)) 8 = rows + word (96 * j) ∧
    TxRecord.InputAt m (rows + word (96 * j)) (inputScript body i j) body.inputs.val[j] :=
  ⟨(done j lt).1, (done.record lt).input (tx.input j valid).2.1⟩

/-- Looking up a copied output recovers its original value and script
pointer even when several outputs have the same contents. -/
theorem Prefix.output (done : Prefix source outputPtr table rows 32 n m)
    (tx : BodyAt source base i body) (lt : j < n) (valid : j < body.outputs.val.length) :
    readLE m (table + word (8 * j)) 8 = rows + word (32 * j) ∧
    TxRecord.OutputAt m (rows + word (32 * j)) (outputScript body j) body.outputs.val[j] :=
  ⟨(done j lt).1, (done.record lt).output (tx.output j valid).2.1⟩

end BtcLean.Impl.ISA.Spend.TxCopy
