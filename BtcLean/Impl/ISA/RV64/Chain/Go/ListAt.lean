import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Ring

/-!
  # A list of block nodes of Go's container/list

  btcd collects the blocks of a reorganization in two lists. A list object has a
  root element and the number of elements. Each element has two links, a pointer
  to the list and a value with its type.

  Checked claims:
  * `ListAt.same`: the list stays while its memory does.
  * `ListAt.new`: `list.New` returns an empty list.
  * `ListAt.first`, `ListAt.last`: the ends of the ring.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages

/-- The element at `x` belongs to the list at `l`. Its value is the block node at
`v`. -/
def ElementAt (m : Memory) (l x v : Word) : Prop :=
  readLE m (x + 16#64) 8 = l ∧ readLE m (x + 24#64) 8 = btcdRV64NodePointerTypeBase ∧
    readLE m (x + 32#64) 8 = v

/-- The ranges of the elements. -/
def elements (xs : List Word) : List (Word × Nat) := xs.map fun x => (x, 40)

/-- The list at `l` has the elements `xs` with the block nodes `vs`. -/
structure ListAt (m : Memory) (l : Word) (xs vs : List Word) : Prop where
  /-- The links. -/
  ring : Ring m l xs l
  /-- The number of elements. -/
  size : readLE m (l + 40#64) 8 = BitVec.ofNat 64 xs.length
  /-- The values. -/
  values : List.Forall₂ (ElementAt m l) xs vs
  /-- No element is nil. -/
  some : ∀ x ∈ xs, x ≠ 0#64
  /-- The elements do not overlap the list object. -/
  away : Away (l, 48) (elements xs)
  /-- They do not overlap each other. -/
  apart : (elements xs).Pairwise Apart

variable {m heap : Memory} {l x v : Word} {xs vs : List Word}

/-- Unchanged memory keeps an element. -/
theorem ElementAt.same (h : ElementAt m l x v) (same : Same (x + 16#64, 24) m heap) :
    ElementAt heap l x v :=
  ⟨(same.read (by region)).trans h.1, (same.read (by region)).trans h.2.1,
    (same.read (by region)).trans h.2.2⟩

/-- The range of an element. -/
theorem mem_elements (mem : x ∈ xs) : (x, 40) ∈ elements xs := List.mem_map_of_mem mem

/-- Unchanged memory keeps the values. -/
theorem values_same (h : List.Forall₂ (ElementAt m l) xs vs)
    (same : ∀ x ∈ xs, Same (x + 16#64, 24) m heap) : List.Forall₂ (ElementAt heap l) xs vs := by
  induction h with
  | nil => exact .nil
  | cons one _ ih =>
    exact .cons (one.same (same _ (.head _))) (ih fun x mem => same x (.tail _ mem))

/-- Unchanged memory keeps the list. -/
theorem ListAt.same (h : ListAt m l xs vs) (one : Same (l, 48) m heap)
    (inner : ∀ s ∈ elements xs, Same s m heap) : ListAt heap l xs vs := by
  refine { h with
    ring := h.ring.same (one.read (by region)) (fun x mem y hit => ?_) (one.read (by region))
    size := (one.read (by region)).trans h.size
    values := values_same h.values fun x mem y hit => ?_ }
  · have part : Part (x, 16) (x, 40) := by region
    exact inner _ (mem_elements mem) y (part y hit)
  · have part : Part (x + 16#64, 24) (x, 40) := by region
    exact inner _ (mem_elements mem) y (part y hit)

/-- An empty list. -/
theorem ListAt.new (next : readLE m l 8 = l) (prev : readLE m (l + 8#64) 8 = l)
    (size : readLE m (l + 40#64) 8 = 0#64) : ListAt m l [] [] :=
  ⟨⟨next, prev⟩, size, .nil, fun _ mem => (nomatch mem), fun _ mem => (nomatch mem), .nil⟩

/-- The first word points to the first element, or to the list if it is empty. -/
theorem ListAt.first (h : ListAt m l xs vs) : readLE m l 8 = xs.headD l := h.ring.first

/-- The second word points to the last element, or to the list if it is empty. -/
theorem ListAt.last (h : ListAt m l xs vs) : readLE m (l + 8#64) 8 = xs.getLastD l := h.ring.last

end BtcLean.Impl.ISA.RV64.Go
