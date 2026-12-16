import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSlots

/-!
  # Preserving the RV64 input state through a helper frame

  Checked claims:
  * Any stack edit below the encoder index preserves all three loop words.
  * The measured input record has the complete 96-byte read grant.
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

/-- A helper's own stack stores cannot change the input array,
the current row or live serializer locals. The caller separately
supplies preservation of the body link inside the spill area. -/
theorem InputHeld.stack (held : InputHeld baseMem tx i h sig method ptr n m)
    (step : Framed m heap sp extent)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + extent ≤ (bodySP + 80).toNat)
    (saved : readLE heap bodySP 8 = readLE m bodySP 8) :
    InputHeld baseMem tx i h sig method ptr n heap := by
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

/-- The allocation bound covers the precise live row, with all
96 bytes readable and the base address above the earlier memory. -/
theorem InputHeld.row (held : InputHeld baseMem tx i h sig method ptr n m) :
    let p := TxCopy.row (TxCopy.position i n method.toUInt32)
    Span held.ctx.space.outputs.grant.readable p 96 ∧ CloneSpan p 96 := by
  have valid := (held.ctx.indexed held.active).valid
  have space := held.ctx.space
  exact ⟨(space.inputs.read.field _ _ (by omega)).mono space.outputs.prior.2.1,
    (CloneInput.fresh (valid.trans_le space.bounds.inputs)).1⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
