import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireRequest

/-!
  # Caller memory retained by the RV64 writer

  Checked claims:
  * Each SHA reply retains the actual caller link and all upper slots.
  * The copied inputs survive the receiver and spill effects.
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

/-- The upper stack above all possible writer spills is unchanged. -/
theorem ShaWriteGrant.above (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = sp) (obj : s.regs 10 = hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ serializerSP.toNat) :
    WireAbove s.mem t.mem (sp.toNat + 40) := by
  have frame := reply.frame
  rw [top, obj] at frame
  intro a k start endAt
  have lower : (0x7000 : Word).toNat = 0x7000 := by decide
  have upper := hi.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  have valid := endAt.trans hashPtr.isLt.le
  exact frame _ _ (separate (by omega) valid (.inl (by omega)))
    (separate (by omega) valid (.inl (by omega)))
    (separate (by decide) valid (.inr endAt))

/-- The saved return address immediately below the spills is unaffected. -/
theorem ShaWriteGrant.savedLink (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = sp) (obj : s.regs 10 = hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ serializerSP.toNat) :
    readLE t.mem sp 8 = readLE s.mem sp 8 := by
  have frame := reply.frame
  rw [top, obj] at frame
  have high := hi.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  have low : (0x7000 : Word).toNat = 0x7000 := by decide
  exact frame _ _ (separate (by omega) (by omega) (.inl (by omega)))
    (separate (by omega) (by omega) (.inr off.symm.le))
    (separate (by decide) (by omega)
      (.inr (le_trans (by omega : sp.toNat + 8 ≤ 0x9000) (by decide))))

/-- When the service spills end before the body link, every live cursor
word and the working transaction survive the update. -/
theorem InputHeld.written (held : InputHeld baseMem tx i h sig method ptr n s.mem)
    (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = sp) (obj : s.regs 10 = hashPtr)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + 40 ≤ bodySP.toNat) :
    InputHeld baseMem tx i h sig method ptr n t.mem := by
  have bound := hi.trans (by decide : bodySP.toNat ≤ serializerSP.toNat)
  have upper : WireAbove s.mem t.mem (sp.toNat + 40) := reply.above top obj lo bound
  refine held.after (reply.driver top obj lo bound).kept ?_ (upper hi (by decide)) ?_
  · intro a k start endAt
    exact upper (hi.trans ((by decide : bodySP.toNat ≤ (bodySP + 80).toNat).trans start)) endAt
  apply held.ctx.data.afterWriter held.ctx.space.bounds held.ctx.source
  intro a k stack region
  exact reply.driver top obj lo bound a k stack (region.storeField 0 _ (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
