import BtcLean.Impl.ISA.LoopKeyRule
import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.TaprootWitness

/-!
  # The witness of a key spend in memory

  The transaction holds the witness as a Go slice of byte slices. The key path
  of Taproot reads the first item, which is the signature, and the last item,
  which can be an annex. Nothing here depends on the architecture.

  Checked claims:
  * An item gives the slice that the functions of the key path read.
  * The last row of the witness is the one that the search for an annex reads.
  * If the witness without its annex is one item, then the first row holds it.
  * Every row holds the item of the witness with the same number.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Taproot (WitnessLast lastItem)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (annex? stripAnnex)

variable {p : Permissions} {I : Word → Prop} {m : Memory} {wit row at_ ptr : Word} {x : Item}
  {items : List Item} {room : Nat} {sig bytes : List UInt8}

/-- Bytes in memory are the slice of an argument. -/
theorem slice_held {cap : Word} (span : Span (Seen p I) ptr bytes.length)
    (held : ∀ i (h : i < bytes.length), m (ptr + word i) = bytes[i].toBitVec)
    (fits : bytes.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63) :
    SliceReg (Seen p I) m ptr (word bytes.length) cap bytes :=
  ⟨rfl, fits, span, ShaReply.reads rfl (fits.1.trans_lt cap.isLt) held⟩

/-- The row of an item holds its slice. -/
theorem Row.slice (h : Row m at_ x) (loose : Loose x p I m) :
    SliceAt (Seen p I) m at_ x.bytes := by
  obtain ⟨span, held, fits, cap⟩ := loose
  obtain ⟨one, two, three⟩ := h
  rw [show at_ + 0 = at_ from BitVec.add_zero at_] at one
  exact (slice_held (cap := word x.cap) span held (by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fits, cap⟩)).at_ one two three

/-- The search for an annex reads the row of the last item. -/
theorem Witnessed.last (h : Witnessed p I m wit items)
    (slice : RV64.NewEngine.SliceAt m (row + 64) wit (word items.length) (word room))
    (few : items.length < 2 ^ 29)
    (null : ∀ x ∈ items, x.bytes ≠ [] → x.ptr ≠ 0) :
    WitnessLast (Seen p I) m row (items.map Item.bytes).reverse := by
  obtain ⟨one, two, -⟩ := slice
  rw [show row + 64 + 0 = row + 64 from BitVec.add_zero _] at one
  rw [show row + 64 + 8 = row + 72 by rw [BitVec.add_assoc]; rfl] at two
  have size : (items.map Item.bytes).reverse.length = items.length := by simp
  have place (some' : 2 ≤ items.length) : lastItem m row (items.map Item.bytes).reverse =
      StackPush.slot wit (items.length - 1) := by
    rw [lastItem, size, StackPush.slot, one]
    congr 2
    omega
  have top (some' : 2 ≤ items.length) : ∃ x rest, items = x :: rest := by
    cases items with
    | nil => simp at some'
    | cons x rest => exact ⟨x, rest, rfl⟩
  refine ⟨by rw [size, two], by omega, fun more => ?_, fun more => ?_, fun bytes more last => ?_,
    fun bytes more last some' => ?_⟩ <;> rw [size] at more <;> rw [place more]
  · have := h.lined
    rw [StackPush.slot, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  · exact h.table.field (24 * (items.length - 1)) 24 (by omega)
  all_goals
    obtain ⟨x, rest, rfl⟩ := top more
    simp only [List.map_cons, List.reverse_cons, List.getLast?_concat, Option.some.injEq] at last
    subst last
    rw [List.length_cons, Nat.add_sub_cancel]
  · exact h.rows.1.slice (h.bytes x (.head _))
  · intro zero
    have start := h.rows.1.1
    rw [show StackPush.slot wit rest.length + 0 = StackPush.slot wit rest.length from
      BitVec.add_zero _, zero] at start
    exact null x (.head _) some' start.symm

/-- Without its annex the witness is one item, and the first row holds it. -/
theorem Witnessed.first (h : Witnessed p I m wit items)
    (shape : stripAnnex (items.map Item.bytes).reverse = [sig]) :
    SliceAt (Seen p I) m wit sig := by
  have start : StackPush.slot wit 0 = wit := BitVec.add_zero wit
  have one := key_items shape
  rw [List.length_reverse, List.length_map] at one
  rcases items with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp at one
  · rw [stripAnnex, Script.Taproot.annex?_eq_none_of_length_lt_two (by simp)] at shape
    obtain rfl : x.bytes = sig := by simpa using shape
    exact start ▸ h.rows.1.slice (h.bytes x (.head _))
  · obtain ⟨-, a, found⟩ := one.resolve_left (by simp)
    rw [stripAnnex, found] at shape
    obtain rfl : y.bytes = sig := by simpa using shape
    exact start ▸ h.rows.2.1.slice (h.bytes y (.tail _ (.head _)))
  · simp at one

/-- Every row holds the item of the witness with the same number, with a capacity of Go. -/
theorem Witnessed.item (h : Witnessed p I m wit items) {j : Nat}
    (at_ : (items.map Item.bytes).reverse[j]? = some bytes) :
    SliceAt (Seen p I) m (wit + word (24 * j)) bytes ∧
      (readLE m (wit + word (24 * j) + 16) 8).toNat < 2 ^ 63 := by
  obtain ⟨rows, -, -, all⟩ := h
  induction items with
  | nil => simp at at_
  | cons x rest ih =>
    rw [List.map_cons, List.reverse_cons, List.getElem?_append] at at_
    split at at_
    · exact ih at_ rows.2 fun y mem => all y (.tail _ mem)
    · rename_i past
      simp only [List.length_reverse, List.length_map, not_lt] at past at_
      obtain ⟨zero, same⟩ := List.getElem?_eq_some_iff.mp at_
      simp only [List.length_singleton, Nat.lt_one_iff] at zero
      obtain rfl : j = rest.length := by omega
      simp only [Nat.sub_self, List.getElem_cons_zero] at same
      subst same
      have loose := all x (.head _)
      refine ⟨rows.1.slice loose, ?_⟩
      rw [show readLE m (wit + word (24 * rest.length) + 16) 8 = word x.cap from rows.1.2.2, word,
        BitVec.toNat_ofNat]
      have := loose.2.2.2
      omega

end BtcLean.Impl.ISA.Loop
