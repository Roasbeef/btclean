import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireLockUpdate
import BtcLean.Impl.ISA.RV64.ExecuteWireDeferReturn

/-!
  # The two RV64 body result words and disarmed defer flag

  Checked claims:
  * The 17-byte store span leaves the active closure and both callers intact.
  * The measured error slots contain the original nil pair.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The two result words and the flag occupy 17 consecutive bytes
between serializer scratch and the deferred closure. -/
theorem deferSaved_frame (m : Memory) (p a b : Word) :
    Framed m (deferSaved m p a b) (p + 71) 17 := by
  intro x n gap
  have first := gap.storeField 1 8 (by decide)
  have second := gap.storeField 9 8 (by decide)
  have flag : DisjointRead (p + 71) 1 x n := fun j hj => le_trans (by decide) (gap j hj)
  rw [BitVec.add_assoc] at first second
  erw [deferSaved, flag.read_store, second.read_store, first.read_store]

/-- The encoder disarmed its defer byte and retained the two nil
error words for the subsequent callback return. -/
def DeferSlots (method : UInt8) (m : Memory) : Prop :=
  SerializerSlots method m ∧ readLE m (serializerSP + 71) 1 = 0 ∧
    readLE m (serializerSP + 72) 8 = 0 ∧ readLE m (serializerSP + 80) 8 = 0

/-- The saved error pair and caller slots follow from the original return. -/
theorem SerializerSlots.disarm (held : SerializerSlots method m) :
    DeferSlots method (deferSaved m serializerSP 0 0) := by
  refine ⟨?_, ?_⟩
  · have frame := deferSaved_frame m serializerSP 0 0
    obtain ⟨link, outer, tx, table, receiver, proto, mode, tag⟩ := held
    constructor
    all_goals rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    exacts [link, outer, tx, table, receiver, proto, mode, tag]
  simp (disch := decide) only [deferSaved, DisjointRead.read_field, readLE_store64, and_self,
    and_true]
  simp [readByte, storeLE]

/-- Later writes below the serializer frame retain the two results,
the disarmed byte, and the exact caller links and arguments. -/
theorem DeferSlots.keep (held : DeferSlots method m)
    (frame : Framed m heap sp n) (hi : sp.toNat + n ≤ serializerSP.toNat) :
    DeferSlots method heap := by
  obtain ⟨⟨link, outer, tx, table, receiver, proto, mode, tag⟩, bit, left, right⟩ := held
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    rw [frame _ _ (separate (hi.trans (by decide)) (by decide) (.inl (hi.trans (by decide))))]
  exacts [link, outer, tx, table, receiver, proto, mode, tag, bit, left, right]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
