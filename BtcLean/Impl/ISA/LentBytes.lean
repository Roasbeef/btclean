import BtcLean.Impl.ISA.GoDeeper

/-!
  # Bytes that a Go routine may read during its whole run

  A routine reads its inputs and objects that a callee has returned. The callee
  may have found such an object in the inputs, or it may have allocated the
  object. In both cases the later callees leave the bytes alone.

  Checked claims:
  * An input and a byte of a new object are such bytes.
  * They keep their values while the routine and its callees change only parts
    of the frame.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A readable byte outside the area `a` that a runtime call leaves alone. -/
structure Lent (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (x : Word) : Prop where
  /-- It can be read. -/
  read : p.readable x
  /-- A runtime call leaves it alone. -/
  safe : H.Safe a.sp m x
  /-- It lies outside the stack area. -/
  off : a.Off x

namespace Lent

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g x o : Word} {k n : Nat}
  {I : Word → Prop} {start m heap : Memory} {rs : List (Nat × Nat)} {cost : Nat}

/-- An input of the routine. -/
theorem input (f : GoFrame p H a g I start m) (read : p.readable x) (mem : I x) :
    Lent p H a m x := ⟨read, f.safe x mem, f.off x mem⟩

/-- A byte of an object that the runtime handed out after the memory `m`. -/
theorem fresh (f : GoFrame p H a g I start m) (read : p.readable x) (free : ¬H.live m x)
    (used : H.live heap x) : Lent p H a heap x :=
  ⟨read, GoHeap.fresh_safe f.used.whole free used, f.used.free_off f.held free⟩

/-- An effect on parts of the frame keeps the byte. -/
theorem after (h : Lent p H a m x) (f : GoFrame p H a g I start m)
    (e : GoEffect p C H a.sp (GoLocals.parts a rs) cost m heap)
    (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top) : Lent p H a heap x ∧ heap x = m x := by
  refine ⟨⟨h.read, h.safe.grown e.grown, h.off⟩, e.kept x h.safe fun r mem => ?_⟩
  obtain ⟨r, one, rfl⟩ := List.mem_map.mp mem
  exact f.held.off_high h.off (inner r one)

/-- A write to an object of the routine keeps the other bytes. -/
theorem beside (h : Lent p H a m x) (own : GoOwned p H a I o n m)
    (writes : Changes [(o, n)] m heap) (off : n ≤ (x - o).toNat) :
    Lent p H a heap x ∧ heap x = m x := by
  have e := own.own (C := ⟨[], 0, 0, 0⟩) (rs := [(o, n)]) (List.mem_singleton_self _) writes
  exact ⟨⟨h.read, h.safe.grown e.grown, h.off⟩, writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact off⟩

/-- After the return the caller may read the byte. -/
theorem higher (h : Lent p H (a.deeper k) m x) (f : GoFrame p H a g I start heap)
    (le : k ≤ a.depth) : Lent p H a m x :=
  have off := (StackArea.off_deeper le).mp h.off
  ⟨h.read, f.held.safe_higher le h.safe off, off⟩

end Lent

end BtcLean.Impl.ISA
