import BtcLean.Impl.ISA.LoopLaterInput
import BtcLean.Impl.ISA.RV64.ModelGiven

/-!
  # The witness of the input in the example memory on RV64

  Checked claims:
  * The engine of the example refers to the record of the input and to the slice of its
    witness.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)

variable {b : Board}

/-- The input and the slice of its witness. -/
theorem input_slice (l : b.scene.Fits) :
    InputSlice permissions (spot 0) b.scene.index Scene.table b.scene.items.length
      b.scene.items.length granted b.memory := by
  obtain ⟨spans, lined, _, _, many, place⟩ := transaction_moved l
  have valid := (List.getElem?_eq_some_iff.mp l.selected).choose
  have eight : spot 0 + 8 + 8 = spot 0 + 16 := by decide
  rw [eight] at many place
  have cell (o : Nat) (fits : o + 8 ≤ 24) :
      readLE b.memory (0x4040 + word o) 8 = readLE b.scene.start (0x4040 + word o) 8 :=
    Taproot.read_kept (fun _ h => memory_same h) (Low.held (a := 0x4040 + word o) (n := 8) (by
      have at_ : (0x4040 + word o : Btcd.RiscV.Word).toNat = 0x4040 + o := by
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
          show (0x4040 : Btcd.RiscV.Word).toNat = 0x4040 from rfl]
        omega
      unfold Low
      omega))
  obtain ⟨one, two, three⟩ := slice_at l
  have ptr := cell 0 (by decide)
  rw [show (0x4040 + word 0 : Btcd.RiscV.Word) = 0x4040 from rfl] at ptr
  refine ⟨spans, lined, ⟨reach (by decide) fun x lo hi => .inr (.inr (.inl ?_)),
    memory_word (k := 9) (by decide), by rw [many]; exact valid⟩, ?_⟩
  · have at_ : (spot 0 + 72).toNat = 0x4000048 := by decide
    omega
  rw [place, show (0x4000 + 64 : Btcd.RiscV.Word) = 0x4040 from rfl]
  exact ⟨ptr.trans one, (cell 8 (by decide)).trans two, (cell 16 (by decide)).trans three⟩

end BtcLean.Impl.ISA.RV64.Model
