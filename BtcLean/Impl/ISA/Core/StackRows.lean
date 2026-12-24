import BtcLean.Impl.ISA.Core.Relocated
import BtcLean.Impl.ISA.Core.StackVector

/-!
  # The headers of a stack in a new block

  When the stack grows, its headers move to another block. The blocks of
  the elements stay where they are.

  Checked claims:
  * The moved headers describe the same elements.
  * They survive every change that misses both kinds of blocks.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The headers of these rows follow each other from `out`. -/
def RowsAt (m : Memory) (out : Word) (rows : List StackRow) : Prop :=
  ∀ i (lt : i < rows.length), rows[i].At m (out + word (24 * i))

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {out array : Word} {size : Nat}
  {rows : List StackRow} {row : StackRow} {rs : List (Word × Nat)}

/-- The rows survive steps that miss the outer block and their own blocks. -/
theorem RowsAt.keeps (h : RowsAt m out rows) (keep : H.Keeps rs m heap)
    (fit : 24 * rows.length ≤ size) (small : size < 2 ^ 64) (own : H.Owned m out size)
    (gap : ∀ r ∈ rs, Apart r (out, size)) (own2 : ∀ b ∈ rowBlocks rows, H.Owned m b.1 b.2)
    (gap2 : ∀ r ∈ rs, ∀ b ∈ rowBlocks rows, Apart r b) : RowsAt heap out rows := by
  intro i lt
  have value : (word (24 * i)).toNat = 24 * i := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have part : Part (out + word (24 * i), 24) (out, size) :=
    Part.at_ (s := (out, size)) (word (24 * i)) 24 (by rw [value]; dsimp only; omega)
  have inner (b : Word × Nat) (mem : b ∈ rows[i].blocks) : b ∈ rowBlocks rows :=
    List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, mem⟩
  exact ByteVector.keeps (h i lt) keep (fun j lt' => own.hit (part _ (hits_offset lt')))
    (fun b mem => own2 b (inner b mem)) (fun r mem => (gap r mem).mono_right part)
    fun r mem b mem' => gap2 r mem b (inner b mem')

/-- The headers have moved and the contents are unchanged. -/
theorem RowsAt.moved (h : RowsAt m out rows) (move : Relocated m heap out array rows.length)
    (data : ∀ i (lt : i < rows.length), ShaReply.argument heap rows[i].ptr
      (word rows[i].bytes.length) = rows[i].bytes) : RowsAt heap array rows := by
  intro i lt
  have old := h i lt
  obtain ⟨first, last, stop⟩ := move.2 i lt _ _ _ ⟨old.first, old.last, old.stop⟩
  exact ⟨first, last, stop, old.fits, old.small, old.null, data i lt⟩

/-- One more row behind the others. -/
theorem RowsAt.snoc (h : RowsAt m out rows) (new : row.At m (out + word (24 * rows.length))) :
    RowsAt m out (rows ++ [row]) := by
  intro i lt
  rw [List.length_append, List.length_singleton] at lt
  by_cases before : i < rows.length
  · rw [List.getElem_append_left before]
    exact h i before
  · obtain rfl : i = rows.length := by omega
    simpa using new

end BtcLean.Impl.ISA.Core
