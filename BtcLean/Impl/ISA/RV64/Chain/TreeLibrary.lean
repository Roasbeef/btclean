import BtcLean.Impl.ISA.RV64.Chain.Shape

/-!
  # The tree functions of the C++ library on RV64

  `std::set` calls two functions of the C++ library: one returns the node before
  another one, the other one adds a new node and balances the tree. Their code
  stays outside the proof. The contract states the caller's duties and the effect.

  Checked claims:
  * `leads_before`: a call of `_Rb_tree_decrement` returns the node before the
    given one.
  * `leads_graft`: a call of `_Rb_tree_insert_and_rebalance` adds a node at the
    given place in the order of the set. The result is again a red-black tree.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry heapScratch)
open Wide

/-- Linked address of `_Rb_tree_decrement`. -/
def coreRV64TreeBeforeBase : Word := 0x861f3e

/-- Linked address of `_Rb_tree_insert_and_rebalance`. -/
def coreRV64TreeGraftBase : Word := 0x862006

/-- The first 32 bytes of a node. -/
abbrev links (a : Word) : Word × Nat := (a, 32)

/-- The function may change the links of the nodes `xs`. They are apart from each
other and from the stack `s` of the function. -/
structure Movable (p : Permissions) (s : Word × Nat) (xs : List Word) : Prop where
  /-- The program may use the bytes. -/
  own : ∀ x ∈ xs, Owned p.readable p.writable 8 (links x)
  /-- They are not on the stack. -/
  gap : ∀ x ∈ xs, Apart s (links x)
  /-- The nodes are apart. -/
  apart : xs.Pairwise fun x y => Apart (links x) (links y)

/-- What `_Rb_tree_decrement` needs. A0 is a node and `x` the one before it. -/
structure Stepping (p : Permissions) (s : State) (h : Word) (t : Shape) (xs ys : List Word)
    (x : Word) : Prop where
  /-- The tree. -/
  tree : SetHeader s.mem h t
  /-- The nodes and the header. -/
  own : Movable p (s.regs 2 - 4096, 4096) (h :: t.list)
  /-- The place of the node. -/
  order : t.list = xs ++ x :: s.regs 10 :: ys

/-- What `_Rb_tree_insert_and_rebalance` needs. A0 tells whether the new node A1 becomes
the left child of A2. The header is A3. The new node goes between `xs` and `ys`. -/
structure Grafting (p : Permissions) (s : State) (t : Shape) (xs ys : List Word) : Prop where
  /-- The tree. -/
  tree : SetHeader s.mem (s.regs 13) t
  /-- The nodes, the header and the new node. -/
  own : Movable p (s.regs 2 - 4096, 4096) (s.regs 11 :: s.regs 13 :: t.list)
  /-- The address of the new node is not null. -/
  nonzero : s.regs 11 ≠ 0#64
  /-- The order of the nodes. -/
  order : t.list = xs ++ ys
  /-- The place in the tree. -/
  place : (s.regs 10 = 1#64 ∧ (t = .leaf ∧ s.regs 12 = s.regs 13 ∨
      ys.head? = some (s.regs 12) ∧ readLE s.mem (s.regs 12 + 16#64) 8 = 0#64)) ∨
    (s.regs 10 = 0#64 ∧ xs.getLast? = some (s.regs 12) ∧
      readLE s.mem (s.regs 12 + 24#64) 8 = 0#64)

/-- The new tree. -/
def Grafted (s : State) (t : Shape) (xs ys : List Word) (heap : Memory) : Prop :=
  Changes (heapScratch s ++ (s.regs 11 :: s.regs 13 :: t.list).map links) s.mem heap ∧
    ∃ t' : Shape, SetHeader heap (s.regs 13) t' ∧ t'.list = xs ++ s.regs 11 :: ys

/-- The contract of the two functions, selected by the program counter. -/
def treeLibrary (p : Permissions) : Library where
  ready s := AbiEntry p 4096 s ∧
    (s.pc = coreRV64TreeBeforeBase ∧ (∃ h t xs ys x, Stepping p s h t xs ys x) ∨
      s.pc = coreRV64TreeGraftBase ∧ ∃ t xs ys, Grafting p s t xs ys)
  reply s t := CoreSha.Back s t ∧
    (s.pc = coreRV64TreeBeforeBase → Changes (heapScratch s) s.mem t.mem ∧
      ∀ h tree xs ys x, Stepping p s h tree xs ys x → t.regs 10 = x) ∧
    (s.pc = coreRV64TreeGraftBase → ∀ tree xs ys, Grafting p s tree xs ys →
      Grafted s tree xs ys t.mem)

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {t : Shape}
  {xs ys : List Word} {h x y : Word}

/-- A call of `_Rb_tree_decrement`. -/
theorem leads_before (cover : lib.Covers (treeLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (tree : SetHeader m h t)
    (own : Movable p (r 2 - 4096#64, 4096) (h :: t.list)) (order : t.list = xs ++ x :: y :: ys)
    (node : r 10 = y) :
    Leads p lib ⟨8789822#64, r, m⟩ (Returned ⟨8789822#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q _ => q 10 = x) := by
  have step : Stepping p ⟨8789822#64, r, m⟩ h t xs ys x := ⟨tree, own, by rw [order, ← node]⟩
  obtain ⟨ready, live, allowed⟩ := cover ⟨8789822#64, r, m⟩ ⟨abi_entry link stack _, .inl
    ⟨rfl, h, t, xs, ys, x, step⟩⟩
  refine .call ready live fun u reply => .done ?_
  obtain ⟨back, before, _⟩ := allowed u reply
  obtain ⟨changes, result⟩ := before rfl
  exact ⟨back, changes, result h t xs ys x step⟩

/-- A call of `_Rb_tree_insert_and_rebalance`. -/
theorem leads_graft (cover : lib.Covers (treeLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (tree : SetHeader m h t)
    (own : Movable p (r 2 - 4096#64, 4096) (x :: h :: t.list)) (nonzero : x ≠ 0#64)
    (order : t.list = xs ++ ys) (node : r 11 = x) (header : r 13 = h)
    (place : (r 10 = 1#64 ∧ (t = .leaf ∧ r 12 = h ∨
        ys.head? = some (r 12) ∧ readLE m (r 12 + 16#64) 8 = 0#64)) ∨
      (r 10 = 0#64 ∧ xs.getLast? = some (r 12) ∧ readLE m (r 12 + 24#64) 8 = 0#64)) :
    Leads p lib ⟨8790022#64, r, m⟩ (Returned ⟨8790022#64, r, m⟩
      ((r 2 - 4096#64, 4096) :: (x :: h :: t.list).map links) fun _ heap =>
        ∃ t' : Shape, SetHeader heap h t' ∧ t'.list = xs ++ x :: ys) := by
  subst node header
  have step : Grafting p ⟨8790022#64, r, m⟩ t xs ys := ⟨tree, own, nonzero, order, place⟩
  obtain ⟨ready, live, allowed⟩ := cover ⟨8790022#64, r, m⟩ ⟨abi_entry link stack _, .inr
    ⟨rfl, t, xs, ys, step⟩⟩
  refine .call ready live fun u reply => .done ?_
  obtain ⟨back, _, graft⟩ := allowed u reply
  obtain ⟨changes, result⟩ := graft rfl t xs ys step
  exact ⟨back, changes, result⟩

end BtcLean.Impl.ISA.RV64.Chain
