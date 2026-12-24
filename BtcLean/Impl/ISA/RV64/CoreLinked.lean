import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.RV64.CoreCode
import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.RV64.CoreWalk

/-!
  # Core's RV64 code that no program step can change

  Every function of the signature check is mapped and executable. No
  executable byte is writable, and the allocator hands out only writable
  bytes. So the code stays mapped at every later point of the run.

  Checked claims:
  * Stores to writable ranges preserve the code.
  * So do checked instructions and replies of the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- All functions of one signature check are mapped and executable. -/
def Linked (p : Permissions) (m : Memory) : Prop :=
  ∀ k : Code, Mapped k.base k.image m ∧ TextAccess p k.base k.image.size

variable {p : Permissions} {m heap : Memory} {rs : List (Word × Nat)} {H : Heap (Data p)}

/-- Changes to writable ranges preserve the code. -/
theorem Linked.changes (h : Linked p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun r mem => writeApart (own r mem) (h k).2.2) (h k).1, (h k).2⟩

/-- Checked steps never change the code. -/
theorem Linked.trace {s t : State} (code : Linked p s.mem) (path : CheckedTrace p s t) :
    Linked p t.mem :=
  fun k => ⟨path.mapped (code k).1 (code k).2.2, (code k).2⟩

/-- A permitted store preserves the code. -/
theorem Linked.store {a v : Word} {n : Nat} (h : Linked p m) (own : Span p.writable a n) :
    Linked p (storeLE n m a v) := fun k =>
  ⟨(h k).1.afterStore n v (writeApart own (h k).2.2), (h k).2⟩

/-- The program owns every byte of the code. -/
theorem Linked.owned (h : Linked p m) (k : Code) : H.Owned m k.base k.image.size := by
  intro i lt
  by_contra free
  exact p.protectedCode _ ((h k).2.2.2 i lt) (H.usable _ _ free).2

/-- Allocator calls preserve the code. -/
theorem Linked.keeps (h : Linked p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (h.owned k) (fun r mem => writeApart (own r mem) (h k).2.2) (h k).1, (h k).2⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
