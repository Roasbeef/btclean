import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.RV64.CoreSession

/-!
  # A stack of items that belongs to a caller on RV64

  The witness of a transaction input is an array of byte vectors. The
  functions that verify a witness program read it and never change it.

  Checked claims:
  * Each item keeps its place and its bytes while a routine works.
  * The first items of an array are such an array too.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The headers of `rows` start at `src`. They and the bytes are in use in
the memory `base` and lie outside the stack `S`. -/
structure RowsInput {ok : Word → Prop} (H : Heap ok) (can : Word → Prop) (S : Word × Nat)
    (base : Memory) (src : Word) (rows : List StackRow) : Prop where
  /-- The headers. -/
  headers : RowsAt base src rows
  /-- They are aligned. -/
  even : src.toNat % 8 = 0
  /-- Their copy fits in one request. -/
  few : rows.length ≤ 2048
  /-- The headers can be read. -/
  read : Span can src (24 * rows.length)
  /-- They are in use. -/
  owned : H.Owned base src (24 * rows.length)
  /-- They are not on the stack. -/
  away : Apart S (src, 24 * rows.length)
  /-- The bytes can be read. -/
  rowRead : ∀ row ∈ rows, Span can row.ptr row.bytes.length
  /-- They are in use. -/
  rowOwned : ∀ row ∈ rows, H.Owned base row.ptr row.bytes.length
  /-- They are not on the stack. -/
  rowAway : ∀ row ∈ rows, Apart S (row.ptr, row.bytes.length)

variable {ok can : Word → Prop} {H : Heap ok} {S : Word × Nat} {base m : Memory} {src : Word}
  {rows : List StackRow} {mine : List (Word × Nat)} {k i n : Nat}

/-- What a routine reads for one item. -/
structure RowNow (can : Word → Prop) (m : Memory) (a : Word) (row : StackRow) : Prop where
  /-- The header can be read. -/
  read : Span can a 24
  /-- It is aligned. -/
  even : a.toNat % 8 = 0
  /-- The start of the bytes. -/
  first : readLE m a 8 = row.ptr
  /-- The end of the bytes. -/
  last : readLE m (a + 8#64) 8 = row.ptr + word row.bytes.length
  /-- There are not too many. -/
  small : row.bytes.length ≤ 32768
  /-- The bytes can be read. -/
  source : Span can row.ptr row.bytes.length
  /-- They are the contents of the item. -/
  data : ShaReply.argument m row.ptr (word row.bytes.length) = row.bytes

/-- Every header is aligned. -/
theorem rowEven {a : Word} (even : a.toNat % 8 = 0) (n : Nat) (few : n ≤ 2048) :
    (a + word (24 * n)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 24 * n < 2 ^ 64 by omega)]
  omega

/-- The items are the same at every point of a routine's work. -/
theorem RowsInput.now (h : RowsInput H can S base src rows) (work : HeapWork H S base m mine k)
    (lt : i < rows.length) : RowNow can m (src + word (24 * i)) rows[i] := by
  have few := h.few
  have row := h.headers i lt
  have mem := List.getElem_mem lt
  have value : (word (24 * i)).toNat = 24 * i := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have part (o : Word) (n : Nat) (fit : o.toNat + n ≤ 24) :
      Part (src + word (24 * i) + o, n) (src, 24 * rows.length) := by
    refine Part.trans (Part.at_ (s := (src + word (24 * i), 24)) o n fit)
      (Part.at_ (s := (src, 24 * rows.length)) _ 24 ?_)
    rw [value]
    dsimp only
    omega
  have own (o : Word) (n : Nat) (fit : o.toNat + n ≤ 24) :
      H.Owned base (src + word (24 * i) + o) n := fun j lt =>
    h.owned.hit (part o n fit _ (hits_offset lt))
  have same (o : Word) (fit : o.toNat + 8 ≤ 24) : readLE m (src + word (24 * i) + o) 8 =
      readLE base (src + word (24 * i) + o) 8 :=
    work.read (own o 8 fit) (h.away.mono_right (part o 8 fit)).reads
  have zero := same 0#64 (by decide)
  rw [BitVec.add_zero] at zero
  have := row.fits
  have := row.small
  refine ⟨h.read.field (24 * i) 24 (by omega), rowEven h.even i (by omega), zero.trans row.first,
    (same 8#64 (by decide)).trans row.last, by omega, h.rowRead _ mem, ?_⟩
  refine (work.argument ?_ ?_).trans row.data <;> rw [row.count]
  · exact h.rowOwned _ mem
  · exact (h.rowAway _ mem).reads

/-- The first items. -/
theorem RowsInput.take (h : RowsInput H can S base src rows) (n : Nat) :
    RowsInput H can S base src (rows.take n) := by
  have few := h.few
  have fit : (rows.take n).length ≤ rows.length := by
    rw [List.length_take]
    omega
  refine ⟨fun i lt => ?_, h.even, by omega, ?_, fun i lt => h.owned i (by omega),
    h.away.mono_right (.head (by omega)), fun row mem => h.rowRead row (List.mem_of_mem_take mem),
    fun row mem => h.rowOwned row (List.mem_of_mem_take mem),
    fun row mem => h.rowAway row (List.mem_of_mem_take mem)⟩
  · rw [List.getElem_take]
    exact h.headers i (by omega)
  · simpa using h.read.field 0 (24 * (rows.take n).length) (by omega)

end BtcLean.Impl.ISA.RV64.CoreSpend
