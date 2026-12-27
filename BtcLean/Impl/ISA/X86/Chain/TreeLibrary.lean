import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The tree functions of the C++ library on x86-64

  `std::set` calls two functions of the C++ library: one returns the node before
  another one, the other one adds a new node and balances the tree. Their code
  stays outside the proof. The contract states the caller's duties and the effect.

  Checked claims:
  * `leads_before`: a call of `_Rb_tree_decrement` returns the node before the
    given one.
  * `leads_graft`: a call of `_Rb_tree_insert_and_rebalance` adds a node at the
    given place in the order of the set. The result is again a red-black tree.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Shape SetHeader Movable links)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- Linked address of `_Rb_tree_decrement`. -/
def coreAMD64TreeBeforeBase : Word := 0xb0ae00

/-- Linked address of `_Rb_tree_insert_and_rebalance`. -/
def coreAMD64TreeGraftBase : Word := 0xb0af80

/-- What `_Rb_tree_decrement` needs. RDI is a node and `x` the one before it. -/
structure Stepping (p : Permissions) (s : State) (h : Word) (t : Shape) (xs ys : List Word)
    (x : Word) : Prop where
  /-- The tree. -/
  tree : SetHeader s.mem h t
  /-- The nodes and the header. The return address is not there. -/
  own : Movable (user p) (s.regs 4 - 4096#64, 4104) (h :: t.list)
  /-- The place of the node. -/
  order : t.list = xs ++ x :: s.regs 7 :: ys

/-- What `_Rb_tree_insert_and_rebalance` needs. DIL tells whether the new node RSI becomes
the left child of RDX. The header is RCX. The new node goes between `xs` and `ys`. -/
structure Grafting (p : Permissions) (s : State) (t : Shape) (xs ys : List Word) : Prop where
  /-- The tree. -/
  tree : SetHeader s.mem (s.regs 1) t
  /-- The nodes, the header and the new node. The return address is not there. -/
  own : Movable (user p) (s.regs 4 - 4096#64, 4104) (s.regs 6 :: s.regs 1 :: t.list)
  /-- The address of the new node is not null. -/
  nonzero : s.regs 6 ≠ 0#64
  /-- The order of the nodes. -/
  order : t.list = xs ++ ys
  /-- The place in the tree. -/
  place : (s.regs 7 = 1#64 ∧ (t = .leaf ∧ s.regs 2 = s.regs 1 ∨
      ys.head? = some (s.regs 2) ∧ readLE s.mem (s.regs 2 + 16#64) 8 = 0#64)) ∨
    (s.regs 7 = 0#64 ∧ xs.getLast? = some (s.regs 2) ∧
      readLE s.mem (s.regs 2 + 24#64) 8 = 0#64)

/-- The new tree. -/
def Grafted (s : State) (t : Shape) (xs ys : List Word) (heap : Memory) : Prop :=
  Changes (scratch s :: (s.regs 6 :: s.regs 1 :: t.list).map links) s.mem heap ∧
    ∃ t' : Shape, SetHeader heap (s.regs 1) t' ∧ t'.list = xs ++ s.regs 6 :: ys

/-- The contract of the two functions, selected by the program counter. -/
def treeLibrary (p : Permissions) : Library where
  ready s := SysVEntry p 4096 s ∧
    (s.pc = coreAMD64TreeBeforeBase ∧ (∃ h t xs ys x, Stepping p s h t xs ys x) ∨
      s.pc = coreAMD64TreeGraftBase ∧ ∃ t xs ys, Grafting p s t xs ys)
  reply s t := CoreSha.Back s t ∧
    (s.pc = coreAMD64TreeBeforeBase → Changes [scratch s] s.mem t.mem ∧
      ∀ h tree xs ys x, Stepping p s h tree xs ys x → t.regs 0 = x) ∧
    (s.pc = coreAMD64TreeGraftBase → ∀ tree xs ys, Grafting p s tree xs ys →
      Grafted s tree xs ys t.mem)

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {t : Shape} {xs ys : List Word} {h x y : Word}

private theorem entry (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (pc : Word) : SysVEntry p 4096 ⟨pc, r, f, m, fs⟩ := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- A call of `_Rb_tree_decrement`. -/
theorem leads_before (cover : lib.Covers (treeLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (tree : SetHeader m h t)
    (own : Movable (user p) (r 4 - 4096#64, 4104) (h :: t.list))
    (order : t.list = xs ++ x :: y :: ys) (node : r 7 = y) :
    Leads p lib ⟨11578880#64, r, f, m, fs⟩ (Returned saved ⟨11578880#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)] fun q _ => q 0 = x) := by
  have step : Stepping p ⟨11578880#64, r, f, m, fs⟩ h t xs ys x :=
    ⟨tree, own, by rw [order, ← node]⟩
  obtain ⟨ready, live, allowed⟩ := cover ⟨11578880#64, r, f, m, fs⟩
    ⟨entry link df stack top _, .inl ⟨rfl, h, t, xs, ys, x, step⟩⟩
  refine .call ready live fun u reply => .done ?_
  obtain ⟨back, before, _⟩ := allowed u reply
  obtain ⟨changes, result⟩ := before rfl
  exact .of back changes (result h t xs ys x step)

/-- A call of `_Rb_tree_insert_and_rebalance`. -/
theorem leads_graft (cover : lib.Covers (treeLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (tree : SetHeader m h t)
    (own : Movable (user p) (r 4 - 4096#64, 4104) (x :: h :: t.list)) (nonzero : x ≠ 0#64)
    (order : t.list = xs ++ ys) (node : r 6 = x) (header : r 1 = h)
    (place : (r 7 = 1#64 ∧ (t = .leaf ∧ r 2 = h ∨
        ys.head? = some (r 2) ∧ readLE m (r 2 + 16#64) 8 = 0#64)) ∨
      (r 7 = 0#64 ∧ xs.getLast? = some (r 2) ∧ readLE m (r 2 + 24#64) 8 = 0#64)) :
    Leads p lib ⟨11579264#64, r, f, m, fs⟩ (Returned saved ⟨11579264#64, r, f, m, fs⟩
      ((r 4 - 4096#64, 4096) :: (x :: h :: t.list).map links) fun _ heap =>
        ∃ t' : Shape, SetHeader heap h t' ∧ t'.list = xs ++ x :: ys) := by
  subst node header
  have step : Grafting p ⟨11579264#64, r, f, m, fs⟩ t xs ys :=
    ⟨tree, own, nonzero, order, place⟩
  obtain ⟨ready, live, allowed⟩ := cover ⟨11579264#64, r, f, m, fs⟩
    ⟨entry link df stack top _, .inr ⟨rfl, t, xs, ys, step⟩⟩
  refine .call ready live fun u reply => .done ?_
  obtain ⟨back, _, graft⟩ := allowed u reply
  obtain ⟨changes, result⟩ := graft rfl t xs ys step
  exact .of back changes result

end BtcLean.Impl.ISA.X86.Chain
