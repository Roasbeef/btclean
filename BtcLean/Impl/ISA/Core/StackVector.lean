import BtcLean.Impl.ISA.Core.StackRow

/-!
  # The script stack in memory

  Core keeps the stack in a vector whose elements are byte vectors. The
  headers of the elements follow each other in the outer block. The last
  element is the top of the stack.

  Checked claims:
  * The stack survives every change that misses its header and its blocks.
  * It also survives stores behind the last header in the outer block.
  * Moving the end by one header adds or removes one element.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The stack with its header at `vec` has these rows, bottom first. The
outer block at `out` has room for `cap` headers. -/
structure StackVector (m : Memory) (vec out : Word) (cap : Nat) (rows : List StackRow) :
    Prop where
  /-- The start of the outer block. -/
  first : readLE m vec 8 = out
  /-- The end of the last header. -/
  last : readLE m (vec + 8#64) 8 = out + word (24 * rows.length)
  /-- The end of the outer block. -/
  stop : readLE m (vec + 16#64) 8 = out + word (24 * cap)
  /-- The headers fit in the outer block. -/
  fits : rows.length ≤ cap
  /-- The outer block is not larger than one request. -/
  small : cap ≤ 8000512
  /-- Only a stack without an outer block has a null pointer. -/
  null : cap = 0 ↔ out = 0
  /-- Every element. -/
  rows : ∀ i (lt : i < rows.length), rows[i].At m (out + word (24 * i))

/-- The blocks of the elements. -/
def rowBlocks (rows : List StackRow) : List (Word × Nat) := rows.flatMap StackRow.blocks

/-- All blocks of the stack, the outer one first. -/
def stackBlocks (out : Word) (cap : Nat) (rows : List StackRow) : List (Word × Nat) :=
  scriptBlocks out (24 * cap) ++ rowBlocks rows

/-- The contents of the stack with the top element first. -/
def stackItems (rows : List StackRow) : List (List UInt8) := (rows.map StackRow.bytes).reverse

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {vec out : Word} {cap i : Nat}
  {rows : List StackRow} {row : StackRow} {rs : List (Word × Nat)}

/-- The blocks after one more element. -/
theorem rowBlocks_snoc : rowBlocks (rows ++ [row]) = rowBlocks rows ++ row.blocks := by
  simp [rowBlocks]

/-- The new element is the top. -/
theorem stackItems_snoc : stackItems (rows ++ [row]) = row.bytes :: stackItems rows := by
  simp [stackItems]

/-- The number of elements. -/
theorem stackItems_length : (stackItems rows).length = rows.length := by simp [stackItems]

/-- A block of an element is a block of the stack. -/
theorem row_block {b : Word × Nat} (mem : row ∈ rows) (own : b ∈ row.blocks) :
    b ∈ stackBlocks out cap rows :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨row, mem, own⟩)

/-- The header of each element lies in the outer block. -/
theorem StackVector.header (h : StackVector m vec out cap rows) (lt : i < cap) :
    ∃ b ∈ scriptBlocks out (24 * cap), Part (out + word (24 * i), 24) b := by
  have := h.small
  have value : (word (24 * i)).toNat = 24 * i := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨(out, 24 * cap), by rw [blocks_some (by omega)]; exact List.mem_singleton_self _,
    Part.at_ (s := (out, 24 * cap)) (word (24 * i)) 24 ?_⟩
  rw [value]
  change 24 * i + 24 ≤ 24 * cap
  omega

/-- The part of the outer block that holds headers. -/
def headerRange (out : Word) (rows : List StackRow) : Word × Nat := (out, 24 * rows.length)

/-- The headers in use are part of the outer block. -/
theorem StackVector.front (h : StackVector m vec out cap rows) :
    headerRange out rows = (out, 0) ∨
      ((out, 24 * cap) ∈ scriptBlocks out (24 * cap) ∧
        Part (headerRange out rows) (out, 24 * cap)) := by
  have := h.fits
  by_cases none : rows.length = 0
  · exact .inl (by simp [headerRange, none])
  · refine .inr ⟨?_, .head (by omega)⟩
    rw [blocks_some (by omega)]
    exact List.mem_singleton_self _

/-- The elements survive steps that miss their headers and their blocks. -/
theorem StackVector.kept (h : StackVector m vec out cap rows) (keep : H.Keeps rs m heap)
    (own : ∀ b ∈ stackBlocks out cap rows, H.Owned m b.1 b.2)
    (front : ∀ r ∈ rs, Apart r (headerRange out rows))
    (gap : ∀ r ∈ rs, ∀ b ∈ rowBlocks rows, Apart r b) (i : Nat)
    (lt : i < rows.length) : rows[i].At heap (out + word (24 * i)) := by
  have := h.small
  have := h.fits
  obtain ⟨b, mem, part⟩ := h.header (lt_of_lt_of_le lt h.fits)
  have mem : b ∈ stackBlocks out cap rows := List.mem_append_left _ mem
  have inner (c : Word × Nat) (own : c ∈ rows[i].blocks) : c ∈ stackBlocks out cap rows :=
    row_block (List.getElem_mem lt) own
  have place : Part (out + word (24 * i), 24) (headerRange out rows) := by
    refine Part.at_ (s := headerRange out rows) (word (24 * i)) 24 ?_
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only [headerRange]
    omega
  exact ByteVector.keeps (h.rows i lt) keep
    (fun j lt' => (own b mem).hit (part _ (hits_offset lt'))) (fun c mem' => own c (inner c mem'))
    (fun r mem' => (front r mem').mono_right place) fun r mem' c own' =>
      gap r mem' c (List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, own'⟩)

/-- The stack survives steps that miss the vector, the headers in use and
the blocks of the elements. -/
theorem StackVector.after (h : StackVector m vec out cap rows) (keep : H.Keeps rs m heap)
    (header : H.Owned m vec 24) (own : ∀ b ∈ stackBlocks out cap rows, H.Owned m b.1 b.2)
    (gap : ∀ r ∈ rs, Apart r (vec, 24)) (front : ∀ r ∈ rs, Apart r (headerRange out rows))
    (gap2 : ∀ r ∈ rs, ∀ b ∈ rowBlocks rows, Apart r b) :
    StackVector heap vec out cap rows := by
  have clear : Clear rs vec 24 := Clear.apart (r := (vec, 24)) gap
  have clear0 : Clear rs vec 8 := by simpa using clear.field 0 8 (by decide)
  exact ⟨(keep.read (header.head 8 (by decide)) clear0).trans h.first,
    (keep.read (header.field 8 8 (by decide)) (clear.field 8 8 (by decide))).trans h.last,
    (keep.read (header.field 16 8 (by decide)) (clear.field 16 8 (by decide))).trans h.stop,
    h.fits, h.small, h.null, h.kept keep own front gap2⟩

/-- A range apart from the outer block is apart from the headers in use. -/
theorem StackVector.apartFront (h : StackVector m vec out cap rows) {r : Word × Nat}
    (gap : ∀ b ∈ stackBlocks out cap rows, Apart r b) : Apart r (headerRange out rows) := by
  rcases h.front with none | ⟨mem, part⟩
  · rw [none]
    exact fun _ _ hit => absurd hit (Nat.not_lt_zero _)
  · exact (gap _ (List.mem_append_left _ mem)).mono_right part

/-- The stack survives steps that miss its header and its blocks. -/
theorem StackVector.keeps (h : StackVector m vec out cap rows) (keep : H.Keeps rs m heap)
    (header : H.Owned m vec 24) (own : ∀ b ∈ stackBlocks out cap rows, H.Owned m b.1 b.2)
    (gap : ∀ r ∈ rs, Apart r (vec, 24))
    (gap2 : ∀ r ∈ rs, ∀ b ∈ stackBlocks out cap rows, Apart r b) :
    StackVector heap vec out cap rows :=
  h.after keep header own gap (fun r mem => h.apartFront (gap2 r mem))
    fun r mem b mem' => gap2 r mem b (List.mem_append_right _ mem')

/-- One more element behind the last one. -/
theorem StackVector.snoc (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (rows.length + 1)))
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * cap)) (fits : rows.length < cap)
    (small : cap ≤ 8000512) (null : out ≠ 0)
    (old : ∀ i (lt : i < rows.length), rows[i].At m (out + word (24 * i)))
    (new : row.At m (out + word (24 * rows.length))) :
    StackVector m vec out cap (rows ++ [row]) := by
  refine ⟨first, by simpa using last, stop, by rw [List.length_append]; exact fits, small,
    ⟨fun eq => by omega, fun eq => absurd eq null⟩, fun i lt => ?_⟩
  rw [List.length_append, List.length_singleton] at lt
  by_cases before : i < rows.length
  · rw [List.getElem_append_left before]
    exact old i before
  · obtain rfl : i = rows.length := by omega
    simpa using new

/-- One element less. -/
theorem StackVector.drop (h : StackVector m vec out cap (rows ++ [row]))
    (first : readLE heap vec 8 = out)
    (last : readLE heap (vec + 8#64) 8 = out + word (24 * rows.length))
    (stop : readLE heap (vec + 16#64) 8 = out + word (24 * cap))
    (old : ∀ i (lt : i < rows.length), rows[i].At heap (out + word (24 * i))) :
    StackVector heap vec out cap rows :=
  ⟨first, last, stop, le_trans (by simp) h.fits, h.small, h.null, old⟩

end BtcLean.Impl.ISA.Core
