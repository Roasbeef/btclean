import BtcLean.Impl.ISA.RV64.ExecuteSerializerBody

/-!
  # The published RV64 buffer and deferred return

  Checked claims:
  * All slice and closure stores are within the local 89-byte range.
  * The ready flag, callback pointer, channel and both slice headers read back exactly.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The linked argument setup stores the live slice and then the closure. -/
def serializerArmed (m : Memory) (sp ptr chan : Word) : Memory :=
  serializerDeferred (serializerSlice m sp ptr) sp ptr chan

/-- All ten changes fit in the interval from the defer flag through
the closure pointer, strictly below the callback's earlier link. -/
theorem serializerArmed_frame {ptr chan : Word} :
    Scan.Framed m (serializerArmed m sp ptr chan) (sp + 71) 89 := by
  intro a n gap
  have atOffset (j size : Nat) (fit : j + size ≤ 89) :
      DisjointRead (sp + 71 + BitVec.ofNat 64 j) size a n :=
    gap.storeField j size fit
  have bit : DisjointRead (sp + 71) 1 a n := fun j hj => le_trans (by decide) (gap j hj)
  have published := atOffset 81 8 (by decide)
  have backing := atOffset 33 8 (by decide)
  have cap := atOffset 49 8 (by decide)
  have len := atOffset 41 8 (by decide)
  have channel := atOffset 25 8 (by decide)
  have fn := atOffset 17 8 (by decide)
  have slice := atOffset 57 24 (by decide)
  rw [BitVec.add_assoc] at published backing cap len channel fn slice
  erw [serializerArmed, serializerDeferred, bit.read_store,
    published.read_store, backing.read_store, cap.read_store, len.read_store,
    channel.read_store, fn.read_store]
  exact serializerSlice_frame _ _ slice

/-- The measured closure includes the same channel and complete
slice as the one forwarded to the body. The defer byte is armed. -/
theorem serializerArmed_fields (m : Memory) (sp ptr chan : Word) :
    let heap := serializerArmed m sp ptr chan
    readLE heap (sp + 71) 1 = 1 ∧ readLE heap (sp + 88) 8 = btcdRV64TxEncodeDeferBase ∧
      readLE heap (sp + 96) 8 = chan ∧ readLE heap (sp + 104) 8 = ptr ∧
      readLE heap (sp + 112) 8 = 8 ∧ readLE heap (sp + 120) 8 = 8 ∧
      readLE heap (sp + 128) 8 = ptr ∧ readLE heap (sp + 136) 8 = 8 ∧
      readLE heap (sp + 144) 8 = 8 ∧ readLE heap (sp + 152) 8 = sp + 88 := by
  dsimp only [serializerArmed, serializerDeferred, serializerSlice]
  simp (disch := decide) only [DisjointRead.read_field, readLE_store64, and_self,
    and_true]
  simp [readByte, storeLE]

end BtcLean.Impl.ISA.RV64.Execute
