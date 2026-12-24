import BtcLean.Impl.ISA.HeapGrant
import BtcLean.Impl.ISA.HeapRegrant
import BtcLean.Impl.ISA.HeapRelease
import BtcLean.Impl.ISA.RV64.Access

/-!
  # Program memory across allocator calls

  Between two points of a routine the program's own stores, library
  replies and allocator calls all change memory. The program still owns
  the bytes that it had before, and those outside a list of ranges have
  their old values.

  Checked claims:
  * Such steps compose, whatever mix of stores and calls they contain.
  * A block that was granted and released on the way leaves no trace in
    the statement about older bytes.
  * A new block overlaps nothing that was in use.
  * Reads, byte slices and mapped code survive outside the ranges.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)

variable {ok : Word → Prop} {H : Heap ok} {rs qs : List (Word × Nat)} {m heap out : Memory}
  {a b x : Word} {n k : Nat}

/-- Every byte of the range is in use by the program. -/
def Heap.Owned (H : Heap ok) (m : Memory) (a : Word) (n : Nat) : Prop :=
  ∀ i < n, H.taken m (a + word i)

/-- Taken bytes outside the ranges keep their values and stay taken. -/
def Heap.Keeps (H : Heap ok) (rs : List (Word × Nat)) (m heap : Memory) : Prop :=
  ∀ x, H.taken m x → Outside rs x → heap x = m x ∧ H.taken heap x

/-- A byte within `n` of the start is one of the bytes of the range. -/
theorem Heap.offset (x a : Word) : a + word (x - a).toNat = x := by
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Part of an owned range is owned. -/
theorem Heap.Owned.field (h : H.Owned m a n) (off count : Nat) (fits : off + count ≤ n) :
    H.Owned m (a + BitVec.ofNat 64 off) count := by
  intro i lt
  have := h (off + i) (by omega)
  rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- The start of an owned range is owned. -/
theorem Heap.Owned.head (h : H.Owned m a n) (count : Nat) (fits : count ≤ n) :
    H.Owned m a count := fun i lt => h i (by omega)

/-- A live block is owned. -/
theorem Heap.block_owned (h : H.block m a n) : H.Owned m a n := H.inside m a n h

/-- A byte that is not taken lies outside every owned range. -/
theorem Heap.free_outside (own : ∀ r ∈ rs, H.Owned m r.1 r.2) (free : ¬H.taken m x) :
    Outside rs x := by
  intro r mem
  by_contra! lt
  exact free (Heap.offset x r.1 ▸ own r mem _ lt)

/-- Changes to owned bytes leave the allocator's view alone. -/
theorem Heap.same (h : Changes rs m heap) (own : ∀ r ∈ rs, H.Owned m r.1 r.2) :
    H.taken heap = H.taken m ∧ H.block heap = H.block m ∧ H.room heap = H.room m :=
  have agree x (free : ¬H.taken m x) := h x (Heap.free_outside own free)
  ⟨H.taken_eq m heap agree, H.block_eq m heap agree, H.room_eq m heap agree⟩

/-- No change at all. -/
theorem Heap.Keeps.refl : H.Keeps rs m m := fun _ own _ => ⟨rfl, own⟩

/-- Consecutive steps with the same ranges compose. -/
theorem Heap.Keeps.trans (h : H.Keeps rs m heap) (k : H.Keeps rs heap out) :
    H.Keeps rs m out := fun x own gap =>
  have first := h x own gap
  have second := k x first.2 gap
  ⟨second.1.trans first.1, second.2⟩

/-- Adding ranges weakens the bound. -/
theorem Heap.Keeps.mono (h : H.Keeps rs m heap) (sub : ∀ r ∈ rs, r ∈ qs) :
    H.Keeps qs m heap := fun x own gap => h x own fun r mem => gap r (sub r mem)

/-- Stores to owned ranges and library replies are such a step. -/
theorem Heap.Keeps.changes (h : Changes rs m heap) (own : ∀ r ∈ rs, H.Owned m r.1 r.2) :
    H.Keeps rs m heap := fun x mine gap =>
  ⟨h x gap, (Heap.same h own).1 ▸ mine⟩

/-- A granted request is such a step. -/
theorem Heap.Grant.keeps (h : H.Grant rs m heap n a) : H.Keeps rs m heap :=
  fun x own gap => ⟨h.kept x own gap, h.taken x own⟩

/-- A returned block is such a step for all other bytes. -/
theorem Heap.Release.keeps (h : H.Release rs m heap a n) : H.Keeps ((a, n) :: rs) m heap :=
  fun x own gap => ⟨h.kept x own gap, h.taken x own (gap _ List.mem_cons_self)⟩

/-- So is a resized block for the bytes outside its old place. -/
theorem Heap.Regrant.keeps (h : H.Regrant rs m heap b k n a) : H.Keeps ((b, k) :: rs) m heap :=
  fun x own gap => ⟨h.kept x own gap, h.taken x own (gap _ List.mem_cons_self)⟩

/-- The new place holds the old contents. -/
theorem Heap.Regrant.argument {len : Word} (h : H.Regrant rs m heap b k n a)
    (old : len.toNat ≤ k) (new : len.toNat ≤ n) :
    ShaReply.argument heap a len = ShaReply.argument m b len := by
  unfold ShaReply.argument
  congr 1
  funext i
  rw [h.copied i.val (lt_of_lt_of_le i.isLt old) (lt_of_lt_of_le i.isLt new)]

/-- Changes to a block that was not in use before do not show. -/
theorem Heap.Keeps.drop (h : H.Keeps rs m heap) (k : H.Keeps ((a, n) :: rs) heap out)
    (fresh : ∀ i < n, ¬H.taken m (a + word i)) : H.Keeps rs m out := fun x own gap =>
  have first := h x own gap
  have second := k x first.2 fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · by_contra! lt
      exact fresh _ lt ((Heap.offset x a).symm ▸ own)
    · exact gap r mem
  ⟨second.1.trans first.1, second.2⟩

/-- A clear owned range is outside the changed ranges at each byte. -/
private theorem clear_outside (gap : Clear rs a n) {i : Nat} (lt : i < n) :
    Outside rs (a + word i) := fun r mem => gap r mem i lt

/-- An owned range stays owned. -/
theorem Heap.Keeps.owned (h : H.Keeps rs m heap) (own : H.Owned m a n) (gap : Clear rs a n) :
    H.Owned heap a n := fun i lt => (h _ (own i lt) (clear_outside gap lt)).2

/-- Each byte of an owned range keeps its value. -/
theorem Heap.Keeps.byte (h : H.Keeps rs m heap) (own : H.Owned m a n) (gap : Clear rs a n)
    {i : Nat} (lt : i < n) : heap (a + word i) = m (a + word i) :=
  (h _ (own i lt) (clear_outside gap lt)).1

/-- A read of an owned range keeps its value. -/
theorem Heap.Keeps.read (h : H.Keeps rs m heap) (own : H.Owned m a n) (gap : Clear rs a n) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (own.head n (by omega)) fun r mem i lt => gap r mem i (by omega)]
    exact congrArg (fun v : BitVec 8 => readLE m a n ||| (v.zeroExtend 64 <<< (8 * n)))
      (h.byte own gap (Nat.lt_succ_self n))

/-- A slice of an owned range keeps its value. -/
theorem Heap.Keeps.argument {len : Word} (h : H.Keeps rs m heap) (own : H.Owned m a len.toNat)
    (gap : Clear rs a len.toNat) :
    ShaReply.argument heap a len = ShaReply.argument m a len := by
  unfold ShaReply.argument
  congr 1
  funext i
  rw [h.byte own gap i.isLt]

/-- Code in owned bytes stays mapped. -/
theorem Heap.Keeps.mapped {code : Array (BitVec 8)} (h : H.Keeps rs m heap)
    (own : H.Owned m a code.size) (gap : Clear rs a code.size) (image : Mapped a code m) :
    Mapped a code heap := fun i lt => (h.byte own gap lt).trans (image i lt)

/-- A new block overlaps no owned range. -/
theorem Heap.Grant.apart (h : H.Grant rs m heap n a) (own : H.Owned m b k) :
    DisjointRead a n b k := by
  intro i lt
  by_contra! inside
  exact h.fresh _ inside ((Heap.offset (b + BitVec.ofNat 64 i) a).symm ▸ own i lt)

/-- The program can use the whole of a new block. -/
theorem Heap.Grant.span (h : H.Grant rs m heap n a) : Span ok a n :=
  ⟨h.fits.le, fun i lt => H.usable m _ (h.fresh i lt)⟩

/-- The program owns the whole of a new block. -/
theorem Heap.Grant.owned (h : H.Grant rs m heap n a) : H.Owned heap a n :=
  Heap.block_owned h.live

end BtcLean.Impl.ISA
