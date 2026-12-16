import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputEnd
import BtcLean.Impl.ISA.X86.ExecuteWireAmountCall

/-!
  # The measured output row and caller in the x86-64 serializer

  Checked claims:
  * The output row is fully readable under its actual grant.
  * Both sets of saves retain the pushed link and establish the live caller words.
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

/-- The input and output helpers use the same 80-byte stack frame. -/
def wireOutputSP : Word := wireInputSP

/-- The effective output at the current index is the one sent next. -/
def OutputHeld.item (held : OutputHeld tx i hash sig method ptr q n m) : TxOut :=
  held.ctx.effective.outputs.val[n]'held.active

/-- The original output allocation covers the entire active record. -/
theorem OutputHeld.row (held : OutputHeld tx i hash sig method ptr q n m) :
    UserSpan held.ctx.space.outputs.grant.readable (TxCopy.outputRow n) 32 := by
  have valid := (held.ctx.outputIndexed held.regular held.active).valid
  have space := held.ctx.space
  have high := (CloneOutput.fresh (valid.trans_le space.bounds.outputs)).1
  refine CloneArray.user ?_ high.2
  exact space.outputs.read.field _ _ (by omega)

/-- The output helper retains the caller link and the scratch and
writer arguments used again by the counted script. -/
def WireOutputSlots (m : Memory) (row : Word) : Prop :=
  readLE m (wireOutputSP + 72) 8 = bodySP + 112 ∧
  readLE m (wireOutputSP + 80) 8 = btcdAMD64TxEncodeBodyBase + 679 ∧
  readLE m (wireOutputSP + 88) 8 = writerPtr ∧ readLE m (wireOutputSP + 96) 8 = hashPtr ∧
  (readLE m (wireOutputSP + 104) 4).truncate 32 = 0 ∧
  readLE m (wireOutputSP + 112) 8 = row ∧ readLE m (wireOutputSP + 120) 8 = buffer ∧
  readLE m (wireOutputSP + 128) 8 = 8 ∧ readLE m (wireOutputSP + 136) 8 = 8

/-- The saves use the original output arguments despite the prologue's
updates to SP and BP. The return word at offset eighty survives. -/
theorem OutputInvocation.saved (inv : OutputInvocation tx i hash sig method ptr q n s) :
    WireOutputSlots (amountSpills (amountSaved s.mem wireOutputSP s.regs) wireOutputSP
      (put (put (put s.regs 4 (wireOutputSP + 72)) 5 (wireOutputSP + 72)) 4 wireOutputSP))
      (TxCopy.outputRow n) := by
  have link : readLE s.mem (wireOutputSP + 80) 8 = btcdAMD64TxEncodeBodyBase + 679 := by
    rw [← inv.link, inv.caller.1]; rfl
  unfold WireOutputSlots amountSaved amountSpills
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, Btcd.RiscV.readLE_store32,
    put, Nat.reduceEqDiff, ↓reduceIte, inv.record,
    inv.caller.2.1, inv.writer.1, inv.writer.2, inv.slice.1, inv.slice.2.1,
    inv.slice.2.2, inv.versions.1, link, and_self, and_true, true_and]
  rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
