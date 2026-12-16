import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputCounted

/-!
  # The x86-64 output script bytes

  Checked claims:
  * An effective output supplies the original allocated bytes or an empty nil slice.
  * The effective amount and counted script complete one canonical output.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The measured pointer addresses the original intact script except
when SINGLE has replaced this row with the nil script. -/
theorem OutputHeld.sourceSlice (held : OutputHeld tx i hash sig method ptr q n m) :
    PayloadSlice m (outputProgram tx.body i n method)
      (word held.item.scriptPubKey.code.val.length) held.item.scriptPubKey.code.val := by
  have entry := held.ctx.outputIndexed held.regular held.active
  have actual := entry.fields.2.2
  rw [entry.pointer, entry.fields.2.1] at actual
  have pass := (held.ctx.frame.serializerArrays held.ctx.data.arrays).outputs
  have row := entry.record.symm.trans
    (pass.read entry.valid (held.ctx.outputBytes n entry.valid))
  change held.item = _ at row
  have small := lt_of_le_of_lt held.scriptBound (by decide : 2 ^ 20 < 2 ^ 64)
  refine ⟨actual, (Nat.mod_eq_of_lt small).symm.le, ?_, ?_⟩
  · unfold outputProgram
    split
    · next blank => left; rw [row, ite_eq_left blank]; rfl
    right
    exact le_trans (by decide) (outputScriptRange held.ctx.space.bounds n entry.valid).1
  unfold outputProgram
  split
  · next blank => rw [row, ite_eq_left blank]; decide
  next keep =>
    rw [row, ite_eq_right keep]
    exact (outputScriptRange held.ctx.space.bounds n entry.valid).2.trans (by decide)

/-- The effective script count follows its amount. -/
def OutputHeld.counted (held : OutputHeld tx i hash sig method ptr q n m) : List UInt8 :=
  held.amountBytes ++ CompactSize.encode (UInt64.ofNat held.item.scriptPubKey.code.val.length)

/-- The measured script completes the next output in wire order. -/
theorem OutputHeld.encoded (held : OutputHeld tx i hash sig method ptr q n m) :
    held.counted ++ held.item.scriptPubKey.code.val =
      SerializerOutputs.bytes held.ctx.effective (n + 1) := by
  rw [SerializerOutputs.step held.active, SerializerOutputs.fields]
  simp only [OutputHeld.counted, OutputHeld.amountBytes, OutputHeld.item, List.append_assoc]

/-- This script fits after the full prefix in the SHA length counter. -/
theorem OutputHeld.scriptRoom (held : OutputHeld tx i hash sig method ptr q n m) :
    held.counted.length + held.item.scriptPubKey.code.val.length < 2 ^ 64 := by
  rw [← List.length_append, held.encoded]
  exact lt_of_le_of_lt (SerializerOutputs.bound (i := i) (sig := sig)
    (method := method.toUInt32) held.ctx.space.bounds held.ctx.size (n + 1)) (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
