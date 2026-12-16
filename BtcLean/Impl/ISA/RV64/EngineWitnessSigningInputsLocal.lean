import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactInput
import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputsCall

/-!
  # Preserving the RV64 body around the two input cursor slots

  Checked claims:
  * Saving the count or either cursor preserves the upper serializer data.
  * Neither cursor save changes the count or the witness flag.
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

variable {prior : List UInt8} {n : Nat}

/-- Stores in the final 32 bytes of the serializer body preserve the live
transaction and caller whenever they also preserve the witness marker. -/
theorem WireBody.localEdit (ctx : WireBody baseMem tx i h sig method ptr m)
    (step : Framed m heap (bodySP + 80) 32)
    (flag : readLE heap (bodySP + 96) 8 = readLE m (bodySP + 96) 8) :
    WireBody baseMem tx i h sig method ptr heap := by
  have frame : BodyFrame m heap := by
    intro a k stack _
    apply step
    have held := stack.storeField ((bodySP + 80).toNat - 0x7000) 32 (by decide)
    exact held
  refine ctx.restore frame.kept ?_ (step _ _ (separate (by decide) (by decide) (by decide))) flag
    (frame.transaction ctx.space.bounds ctx.size ctx.source ctx.data)
  intro a k lo hi
  exact step a k (separate (by decide) (hi.trans hashPtr.isLt.le)
    (.inl ((by decide : (bodySP + 80).toNat + 32 ≤ serializerSP.toNat).trans lo)))

/-- The saved count lies inside the final 32 bytes of the body frame. -/
theorem inputLength_frame (count : Word) :
    Framed m (storeLE 8 m (bodySP + 88) count) (bodySP + 80) 32 := by
  intro a k gap
  exact DisjointRead.read_store (gap.storeField 8 8 (by decide)) _ _

/-- The two saves target the first and last words of the same local range. -/
theorem inputCursors_frame (index address : Word) :
    Framed m (inputCursors m bodySP index address) (bodySP + 80) 32 := by
  intro a k gap
  unfold inputCursors
  exact (DisjointRead.read_store (gap.storeField 24 8 (by decide)) _ _).trans
    (DisjointRead.read_store (gap.storeField 0 8 (by decide)) _ _)

/-- The current index and slot pointer surround the saved count and flag. -/
theorem inputCursors_read (m : Memory) (index address : Word) :
    let dest := inputCursors m bodySP index address
    readLE dest (bodySP + 80) 8 = index ∧
    readLE dest (bodySP + 88) 8 = readLE m (bodySP + 88) 8 ∧
    readLE dest (bodySP + 96) 8 = readLE m (bodySP + 96) 8 ∧
    readLE dest (bodySP + 104) 8 = address := by
  dsimp only [inputCursors]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
