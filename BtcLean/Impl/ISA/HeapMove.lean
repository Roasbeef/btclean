import BtcLean.Impl.ISA.HeapGrantChanges
import BtcLean.Impl.ISA.HeapRegrant
import BtcLean.Impl.ISA.HeapRelease

/-!
  # A block can change its size by moving

  An allocator that can only grant and release blocks can also resize one. It
  grants a new block, copies the common prefix and releases the old block.

  Checked claim:
  * These three steps are a change of size in the sense of the contract.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {m mid heap : Memory} {rs : List (Word × Nat)}
  {n k i : Nat} {a b x : Word}

/-- The memory with `n` bytes from `b` also at `a`. -/
def filled (m : Memory) (a b : Word) (n : Nat) : Memory :=
  fun x => if (x - a).toNat < n then m (b + (x - a)) else m x

/-- Only the destination has changed. -/
theorem filled_changes : Changes [(a, n)] m (filled m a b n) :=
  fun _ gap => ite_eq_right (not_lt.mpr (gap _ List.mem_cons_self))

/-- The bytes have arrived. -/
theorem filled_read (small : n < 2 ^ 64) (lt : i < n) :
    filled m a b n (a + word i) = m (b + word i) := by
  have at_ : a + word i - a = word i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have value : (word i).toNat = i := by rw [word, BitVec.toNat_ofNat]; omega
  rw [filled, at_, value, ite_eq_left lt]

/-- A grant, a copy and a release together resize the block. -/
theorem Heap.Grant.regrant (g : H.Grant [] m mid n a) (pos : 0 < n) (small : n ≤ 57344)
    (old : H.block m b k) (some : 0 < k)
    (r : H.Release [] (filled mid a b (min k n)) heap b k) :
    H.Regrant rs m heap b k n a := by
  have own : ∀ r ∈ [(a, min k n)], H.Owned mid r.1 r.2 :=
    List.forall_mem_singleton.mpr (g.owned.head _ (min_le_right _ _))
  have next := g.changes (filled_changes (b := b) (n := min k n)) own
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .head (min_le_right _ _)⟩)
  have none (x : Word) : Outside [] x := fun _ mem => absurd mem List.not_mem_nil
  have apart : Apart (a, n) (b, k) := Apart.of_reads (r := (b, k)) (next.apart
    (Heap.block_owned old))
  have far (i : Nat) (lt : i < n) : k ≤ (a + word i - b).toNat := not_lt.mp fun hit =>
    apart _ (hits_offset (a := a) (i := i) lt) hit
  have outside (y : Word) (gap : k ≤ (y - b).toNat) : Outside [(b, k)] y :=
    List.forall_mem_singleton.mpr gap
  refine ⟨fun i lt own => absurd own (g.fresh i lt), g.aligned, g.nonzero, g.fits,
    fun i one two => ?_, fun y own gap => ?_, fun y own gap => r.taken y (next.taken y own) gap,
    r.blocks _ _ next.live fun same => ?_, fun c j live other => r.blocks _ _
      (next.blocks c j live) other, fun j room => r.room j (next.room j ?_)⟩
  · have lt : i < min k n := lt_min one two
    refine (r.kept _ (next.owned i two) (outside _ (far i two))).trans ?_
    exact (filled_read (by omega) lt).trans (g.kept _ (Heap.block_owned old i one) (none _))
  · exact (r.kept y (next.taken y own) (outside y (gap _ List.mem_cons_self))).trans
      (next.kept y own (none y))
  · subst same
    exact apart a (by simpa [Hits] using pos) (by simpa [Hits] using some)
  · rwa [units_one small]

end BtcLean.Impl.ISA
