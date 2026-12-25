import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.StackNested

/-!
  # The operands of a nested call

  A caller of the signature hash keeps the operands outside its own stack
  block. The block of the call lies inside it, so the operands also lie
  outside the block of the call.

  Checked claims:
  * Every operand of the BIP341 hash passes from the block of the caller to
    each smaller block.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Serialize
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {ok : Word → Prop} {z y : Word × Nat} {sp d : Word} {m : Memory}

namespace Core

/-- An output record outside a block is outside each nested block. -/
theorem Bip143.OutputRow.nested {row data : Word} {out : TxOut}
    (h : Bip143.OutputRow ok z sp m row data out) (fit : StackBlock.Nested z y d) :
    Bip143.OutputRow ok y (sp + d) m row data out :=
  { h with record := h.record.nested fit, payload := h.payload.nested fit }

namespace Bip341

variable {tx row exec cache coin data : Word} {i : Nat} {body : TxBody} {input : TxIn}
  {outs : List TxOut} {out : TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}

/-- The transaction is an operand of each nested call. -/
theorem Operands.nested (h : Operands ok z sp m tx row i body input)
    (fit : StackBlock.Nested z y d) : Operands ok y (sp + d) m tx row i body input :=
  { h with
    header := h.header.nested fit
    record := h.record.nested fit
    output := fun out at_ => by
      obtain ⟨a, data, eq, even, rec⟩ := h.output out at_
      exact ⟨a, data, eq, even, rec.nested fit⟩ }

/-- The prepared hashes are an operand of each nested call. -/
theorem Prepared.nested (h : Prepared ok z sp m cache coin data i body outs out)
    (fit : StackBlock.Nested z y d) :
    Prepared ok y (sp + d) m cache coin data i body outs out :=
  { h with area := h.area.nested fit, record := h.record.nested fit }

/-- The execution data is valid around any block that it avoids. -/
theorem ExecData.around (h : ExecData ok z sp m exec i body annex ext)
    {sq : Word} (area : StackBlock.Foreign ok y sq exec 121) :
    ExecData ok y sq m exec i body annex ext :=
  { h with area := area }

end BtcLean.Impl.ISA.Core.Bip341
