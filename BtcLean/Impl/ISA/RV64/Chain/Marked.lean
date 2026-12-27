import BtcLean.Impl.ISA.RV64.Chain.ChoiceNext

/-!
  # The nodes whose status btcd's connectBestChain changes

  The function changes only the status of nodes of the new block's chain. It never changes the
  bit that says that the database has the block.

  Checked claims:
  * `raise_marked`, `withFlag_marked`, `refuse_marked`: the changes of the status are like this.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- Only the first `n + 1` nodes below `y` have a new status, and bit 0 stays the same. -/
def Marked (S : Given) (y : Word) (n : Nat) (W W' : Word → Word) : Prop :=
  ∀ x, W' x = W x ∨ (∃ j ≤ n, back S y j = x) ∧ W' x &&& 1#64 = W x &&& 1#64

variable {S : Given} {y v : Word} {n k : Nat} {W W' W'' : Word → Word} {xs : List Word} {b : Word}

/-- Nothing has changed. -/
theorem Marked.refl : Marked S y n W W := fun _ => .inl rfl

/-- One change after the other. -/
theorem Marked.trans (one : Marked S y n W W') (two : Marked S y n W' W'') :
    Marked S y n W W'' := fun x => by
  rcases one x with a | ⟨a, bit⟩ <;> rcases two x with b | ⟨b, bit'⟩
  · exact .inl (b.trans a)
  · exact .inr ⟨b, by rw [bit', a]⟩
  · exact .inr ⟨a, by rw [b, bit]⟩
  · exact .inr ⟨a, bit'.trans bit⟩

private theorem same_bit {w b : Word} (even : b &&& 1#64 = 0#64) :
    (w ||| b) &&& 255#64 &&& 1#64 = w &&& 1#64 := by bv_decide

/-- The nodes `xs` get a new bit. -/
theorem raise_marked (sub : ∀ x ∈ xs, ∃ j ≤ n, back S y j = x) (even : b &&& 1#64 = 0#64) :
    Marked S y n W (raise W xs b) := fun x => by
  rw [raise]
  split_ifs with mem
  · exact .inr ⟨sub x mem, same_bit even⟩
  · exact .inl rfl

/-- One node gets a new bit. -/
theorem withFlag_marked (sub : ∃ j ≤ n, back S y j = v) (even : b &&& 1#64 = 0#64) :
    Marked S y n W (withFlag W v b) := fun x => by
  rw [withFlag, Function.update_apply]
  split_ifs with eq
  · exact .inr ⟨eq ▸ sub, by rw [eq, same_bit even]⟩
  · exact .inl rfl

/-- The nodes of the chain that ends with `y`. -/
theorem climb_sub (le : k ≤ n + 1) : ∀ x ∈ climb S y k, ∃ j ≤ n, back S y j = x := fun x mem => by
  obtain ⟨j, lt, eq⟩ := mem_climb.mp mem
  exact ⟨j, by omega, eq⟩

/-- A failed check changes the status of these nodes. -/
theorem refuse_marked {i : Nat} (le : k ≤ n + 1) (here : (climb S y k)[i]? = some v) :
    Marked S y n W (Chain.refuse W (climb S y k) i v) := by
  have sub := climb_sub (S := S) (y := y) le
  exact ((raise_marked (fun x mem => sub x (List.mem_of_mem_take mem)) (by decide)).trans
    (withFlag_marked (sub v (List.mem_of_getElem? here)) (by decide))).trans
      (raise_marked (fun x mem => sub x (List.mem_of_mem_drop mem)) (by decide))

end BtcLean.Impl.ISA.RV64.Chain
