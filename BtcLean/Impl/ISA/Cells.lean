import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.RangeOffsets

/-!
  # The local variables of a frame

  A long function keeps many local variables of one, four or eight bytes.
  A list of offsets, sizes and values describes all of them at once.

  Checked claims:
  * The variables survive every step that leaves their slots alone.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open StackBlock (spots)

/-- Each listed offset from `sp` holds its value in the listed number of
bytes. -/
def Cells (m : Memory) (sp : Word) (vals : List (Word × Nat × Word)) : Prop :=
  ∀ v ∈ vals, readLE m (sp + v.1) v.2.1 = v.2.2

/-- The slots of these variables. -/
def cellSlots (vals : List (Word × Nat × Word)) : List (Word × Nat) :=
  vals.map fun v => (v.1, v.2.1)

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {sp : Word}
  {vals : List (Word × Nat × Word)} {rs os : List (Word × Nat)}

/-- The slot of a listed variable. -/
private theorem listed {v : Word × Nat × Word} (mem : v ∈ vals) :
    (sp + v.1, v.2.1) ∈ spots sp (cellSlots vals) :=
  List.mem_map.mpr ⟨(v.1, v.2.1), List.mem_map.mpr ⟨v, mem, rfl⟩, rfl⟩

/-- A bound on the changes may list further ranges. -/
theorem Changes.wider {r : Word × Nat} (h : Changes [r] m heap) : Changes (r :: rs) m heap :=
  h.parts (List.forall_mem_singleton.mpr ⟨r, List.mem_cons_self, .refl⟩)

/-- The further range may also come first. -/
theorem Changes.behind {r : Word × Nat} (h : Changes rs m heap) : Changes (r :: rs) m heap :=
  h.parts fun q mem => ⟨q, List.mem_cons_of_mem _ mem, .refl⟩

/-- The variables survive a step that leaves their slots alone. -/
theorem Cells.keeps (h : Cells m sp vals) (keep : H.Keeps rs m heap)
    (own : ∀ q ∈ spots sp (cellSlots vals), H.Owned m q.1 q.2)
    (gap : ∀ r ∈ rs, ∀ q ∈ spots sp (cellSlots vals), Apart r q) : Cells heap sp vals :=
  fun v mem => (keep.read (own _ (listed mem)) (Clear.apart (r := (sp + v.1, v.2.1))
    fun r mem' => gap r mem' _ (listed mem))).trans (h v mem)

/-- So they do when only stores happen. -/
theorem Cells.changes (h : Cells m sp vals) (keep : Changes rs m heap)
    (gap : ∀ r ∈ rs, ∀ q ∈ spots sp (cellSlots vals), Apart r q) : Cells heap sp vals :=
  fun v mem => (keep.read (Clear.apart (r := (sp + v.1, v.2.1))
    fun r mem' => gap r mem' _ (listed mem))).trans (h v mem)

end BtcLean.Impl.ISA
