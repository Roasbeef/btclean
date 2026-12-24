import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.X86.CheckSigCode
import BtcLean.Impl.ISA.X86.HeapLibrary
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # Code that no program step can change

  Every function of the signature check is mapped and executable. No
  executable byte is writable, and the allocator hands out only writable
  bytes. So the code stays mapped at every later point of the run.

  Checked claims:
  * Stores to writable ranges preserve the code.
  * So do checked instructions and replies of the allocator.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- All functions of one signature check are mapped and executable. -/
def Linked (p : Permissions) (m : Memory) : Prop :=
  ∀ k : Code, Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size

variable {p : Permissions} {m heap : Memory} {rs : List (Word × Nat)} {H : Heap (Data p)}

/-- Changes to writable ranges preserve the code. -/
theorem Linked.changes (h : Linked p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

/-- A permitted store preserves the code. -/
theorem Linked.store {a v : Word} {n : Nat} (h : Linked p m) (own : UserSpan p.writable a n) :
    Linked p (storeLE n m a v) := fun k =>
  ⟨(h k).1.afterStore n v (own.apart (h k).2), (h k).2⟩

/-- Checked instructions preserve the code. -/
theorem Linked.trace {s t : State} (h : Linked p s.mem) (path : CheckedTrace p s t) :
    Linked p t.mem := fun k =>
  ⟨fun i lt => (path.frame (p.protectedCode _ ((h k).2.2 i lt).2)).trans ((h k).1 i lt), (h k).2⟩

/-- The program owns every byte of the code. -/
theorem Linked.owned (h : Linked p m) (k : Code) : H.Owned m k.base k.image.size := by
  intro i lt
  by_contra free
  exact p.protectedCode _ ((h k).2.2 i lt).2 (H.usable _ _ free).2.2

/-- Allocator calls preserve the code. -/
theorem Linked.keeps (h : Linked p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (h.owned k) (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

end BtcLean.Impl.ISA.X86.CheckSig
