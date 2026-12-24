import BtcLean.Impl.ISA.RV64.OpCheckSigShared
import BtcLean.Impl.ISA.GoStack

/-!
  # A store into the engine leaves the memory around the RV64 opcode in place

  Checked claims:
  * The facts about the heap survive a store into the engine.
  * The store does not change the room of the heap.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV

variable {H : GoHeap} {a : StackArea} {live : Word → Prop} {old vm pair main : Word}
  {m : Memory}

/-- The pops of the opcode change one word of the engine. The runtime has no
record there, so its view of the memory stays the same. -/
theorem Shared.stored (h : Shared H a live old vm pair main m) (off : Nat) (value : Word)
    (fits : off + 8 ≤ 440) :
    Shared H a live old vm pair main (storeLE 8 m (vm + BitVec.ofNat 64 off) value) ∧
      H.room (storeLE 8 m (vm + BitVec.ofNat 64 off) value) = H.room m := by
  obtain ⟨live, room⟩ := H.view m (storeLE 8 m (vm + BitVec.ofNat 64 off) value) fun x mine => by
    simp only [storeLE]
    refine ite_eq_right fun inside => ?_
    have byte := h.engine.2 (off + (x - (vm + BitVec.ofNat 64 off)).toNat) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.add_comm, BitVec.sub_add_cancel] at byte
    exact byte.safe.user mine
  generalize storeLE 8 m (vm + BitVec.ofNat 64 off) value = heap at live room ⊢
  have safe {x : Word} (s : H.Safe a.sp m x) : H.Safe a.sp heap x :=
    ⟨by rw [live]; exact s.live, s.user, s.high⟩
  have all {b : Word} {n : Nat} (s : Span (a.Spared H m) b n) : Span (a.Spared H heap) b n :=
    s.mono fun _ k => ⟨k.away, safe k.safe⟩
  exact ⟨⟨h.place, ⟨h.used.area.mono fun _ k => safe k, fun x low high => by
    rw [live]; exact h.used.whole x low high⟩,
    h.frames.mono fun x k => by rw [live]; exact k, all h.upper, fun b n span away =>
      all (h.live b n span away), all h.engine, all h.pair, all h.items⟩, room⟩

end BtcLean.Impl.ISA.RV64.OpCheckSig
