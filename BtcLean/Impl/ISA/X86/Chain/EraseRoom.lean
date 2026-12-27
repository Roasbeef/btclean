import BtcLean.Impl.ISA.RV64.Chain.SetErase
import BtcLean.Impl.ISA.X86.Chain.EraseFrame

/-!
  # The stack and the nodes during the deletion of a set in Core on x86-64

  Checked claims:
  * `Room.less`, `room_three`: the stack of a deletion. One call of the function handles
    nine levels of the tree, and the function needs at most 4552 bytes below its return
    address for a tree of height 35.
  * `node_left`: the nodes that are left while a tree is deleted.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Dying Planted Shape nodes)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {m mid heap : Memory} {x sp e a q : Word}
  {t1 t2 : Shape} {red : Bool} {S : Word × Nat} {j k : Nat}

/-- The stack `S` has room for the loops of the function with the stack pointer `sp` and
for `k` nested calls. -/
def Room (p : Permissions) : Nat → Word × Nat → Word → Prop
  | 0, S, sp => Owned (reads p) (writes p) 16 (sp - 4112#64, 4144) ∧ Part (sp - 4112#64, 4144) S
  | k + 1, S, sp => (Owned (reads p) (writes p) 16 (sp - 4112#64, 4144) ∧
      Part (sp - 4112#64, 4144) S) ∧ ∃ S', Part S' S ∧ Apart S' (sp - 80#64, 112) ∧
        Room p k S' (sp - 112#64)

/-- The part for the loops. -/
theorem Room.here (h : Room p k S sp) : Owned (reads p) (writes p) 16 (sp - 4112#64, 4144) ∧
    Part (sp - 4112#64, 4144) S := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- Fewer calls. -/
theorem Room.less (h : Room p k S sp) (le : j ≤ k) : Room p j S sp := by
  induction j generalizing k S sp with
  | zero => exact h.here
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨here, S', part, gap, more⟩ := h
    exact ⟨here, S', part, gap, ih more (by omega)⟩

/-- The stack for a call and three nested ones. -/
theorem room_three (own : Owned (reads p) (writes p) 16 (e - 4552#64, 4552)) :
    Room p 3 (e - 4552#64, 4480) (e - 104#64) := by
  have two : e - 104#64 - 112#64 = e - 216#64 := by rw [BitVec.sub_sub]; rfl
  have three : e - 216#64 - 112#64 = e - 328#64 := by rw [BitVec.sub_sub]; rfl
  have four : e - 328#64 - 112#64 = e - 440#64 := by rw [BitVec.sub_sub]; rfl
  refine ⟨⟨by region, by region⟩, (e - 4552#64, 4368), by region, by region, ?_⟩
  rw [two]
  refine ⟨⟨by region, by region⟩, (e - 4552#64, 4256), by region, by region, ?_⟩
  rw [three]
  refine ⟨⟨by region, by region⟩, (e - 4552#64, 4144), by region, by region, ?_⟩
  rw [four]
  exact ⟨by region, by region⟩

/-- The nodes of `t2` and then the node `x` have been returned. -/
theorem node_left (dying : Dying (user p) H S (t1.list ++ x :: t2.list) m)
    (right : Since H (nodes t2.list) [S] 0 m mid) (here : Since H [(x, 72)] [S] 0 mid heap)
    (tree : Planted m t1 a q) : Dying (user p) H S t1.list heap ∧ Planted heap t1 a q ∧
      Since H (nodes (x :: t2.list)) [S] 0 m heap := by
  have all : t1.list ++ x :: t2.list = (t1.list ++ [x]) ++ t2.list := by simp
  rw [all] at dying
  have rest := dying.rest right
  have here : Since H (nodes [x]) [S] 0 mid heap := here
  refine ⟨rest.rest here, tree.copied fun y mem i lt => ?_, (right.both here).more ?_⟩
  · exact (rest.copy here y mem i (by omega)).trans
      (dying.copy right y (List.mem_append_left _ mem) i (by omega))
  · intro b mem
    simp only [nodes, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem ⊢
    tauto

end BtcLean.Impl.ISA.X86.Chain
