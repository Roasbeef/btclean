import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputEnd
import BtcLean.Impl.ISA.RV64.ExecuteWireOutputCall

/-!
  # The RV64 output writer save area

  Checked claims:
  * The shared row grant covers the byte check and the amount.
  * Both parts of the prologue preserve the output cursor and the body link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The output helper occupies 80 bytes below the serializer. -/
def wireOutputSP : Word := bodySP - 80

/-- The saved record and interface words will be reloaded for the
locking script after the first SHA response. -/
def OutputSlots (m : Memory) (p : Word) : Prop :=
  readLE m (wireOutputSP + 0) 8 = btcdRV64TxEncodeBodyBase + 464 ∧
  readLE m (wireOutputSP + 88) 8 = writerPtr ∧ readLE m (wireOutputSP + 96) 8 = hashPtr ∧
  (readLE m (wireOutputSP + 104) 4).truncate 32 = 0 ∧ readLE m (wireOutputSP + 112) 8 = p ∧
  readLE m (wireOutputSP + 120) 8 = buffer ∧ readLE m (wireOutputSP + 128) 8 = 8 ∧
  readLE m (wireOutputSP + 136) 8 = 8

/-- The original allocation still grants the whole output row. -/
theorem OutputHeld.row (held : OutputHeld baseMem tx i h sig method ptr n m) :
    Span held.ctx.space.outputs.grant.readable (TxCopy.outputRow n) 32 ∧
      CloneSpan (TxCopy.outputRow n) 32 := by
  have valid := (held.ctx.outputIndexed held.active).valid
  have space := held.ctx.space
  exact ⟨space.outputs.read.field _ _ (by omega),
    (CloneOutput.fresh (valid.trans_le space.bounds.outputs)).1⟩

/-- A helper's own stack stores cannot change the output array,
the current row or live serializer locals. The caller separately
supplies preservation of the body link inside the spill area. -/
theorem OutputHeld.stack (held : OutputHeld baseMem tx i h sig method ptr n m)
    (step : Framed m heap sp extent)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + extent ≤ (bodySP + 80).toNat)
    (saved : readLE heap bodySP 8 = readLE m bodySP 8) :
    OutputHeld baseMem tx i h sig method ptr n heap := by
  have bound := hi.trans (by decide : (bodySP + 80).toNat ≤ serializerSP.toNat)
  have localFrame : BodyFrame m heap := by
    intro a k stack _
    have sub := stack.storeField (sp.toNat - 0x7000) extent (by omega)
    have eq : (0x7000 : Word) + word (sp.toNat - 0x7000) = sp := by
      change word 0x7000 + word _ = sp
      unfold word
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat]
      rfl
    rw [eq] at sub
    exact step a k sub
  refine held.after localFrame.kept ?_ saved (localFrame.transaction held.ctx.space.bounds
    held.ctx.size held.ctx.source held.ctx.data)
  intro a k start endAt
  exact step a k (separate (by omega) (endAt.trans hashPtr.isLt.le)
    (.inl (hi.trans start)))

/-- A change within the scratch slice leaves the effective output,
outgoing cursor and earlier signing data intact. -/
theorem OutputHeld.buffered (held : OutputHeld baseMem tx i h sig method ptr n m)
    (frame : Framed m heap buffer 8) : OutputHeld baseMem tx i h sig method ptr n heap := by
  have data : BodyFrame m heap := fun a k _ safe => frame a k safe
  refine held.after data.kept ?_ (frame _ _ (separate (by decide) (by decide) (by decide)))
    (data.transaction held.ctx.space.bounds held.ctx.size held.ctx.source held.ctx.data)
  intro a k _ hi
  exact frame _ _ (separate (by decide) (hi.trans hashPtr.isLt.le)
    (.inr (hi.trans (by decide))))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
