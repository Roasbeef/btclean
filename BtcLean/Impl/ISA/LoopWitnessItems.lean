import BtcLean.Impl.ISA.LoopKept

/-!
  # The witness of an input in memory

  The witness of an input is a Go slice of byte slices. The bytes are inputs of the
  loop. Before the checks of verifyWitnessProgram an item can have any length.

  Checked claims:
  * `loose_kept` and `Witnessed.kept`: the facts survive with the inputs.
  * `Witnessed.sizes`: the rows hold the lengths of the items.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The bytes of the item are inputs, and its capacity is a valid Go slice
capacity. The item can have any length. -/
def Loose (x : Item) (p : Permissions) (I : Word → Prop) (m : Memory) : Prop :=
  Span (Seen p I) x.ptr x.bytes.length ∧
    (∀ i (h : i < x.bytes.length), m (x.ptr + word i) = x.bytes[i].toBitVec) ∧
    x.bytes.length ≤ x.cap ∧ x.cap < 2 ^ 63

/-- The rows at `wit` hold the items of a witness. The last item of the witness is
the first one of the list. -/
structure Witnessed (p : Permissions) (I : Word → Prop) (m : Memory) (wit : Word)
    (items : List Item) : Prop where
  /-- The slice records. -/
  rows : Rows m wit items
  /-- They are inputs. -/
  table : Span (Seen p I) wit (24 * items.length)
  /-- They are aligned. -/
  lined : wit.toNat % 8 = 0
  /-- The bytes. -/
  bytes : ∀ x ∈ items, Loose x p I m

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {wit array : Word} {x : Item}
  {items rest front : List Item}

/-- An item that is not too long can go to the stack. -/
theorem Loose.short (h : Loose x p I m) (few : x.bytes.length ≤ 520) : x.At p I m :=
  ⟨h.1, h.2.1, few, h.2.2⟩

/-- An item survives with the inputs. -/
theorem loose_kept (h : Loose x p I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    Loose x p J heap :=
  ⟨h.1.mono fun x s => ⟨s.1, (same x s.2).1⟩,
    fun i lt => ((same _ (h.1.2 i lt).2).2).trans (h.2.1 i lt), h.2.2⟩

/-- So does the witness. -/
theorem Witnessed.kept (h : Witnessed p I m wit items) (same : ∀ x, I x → J x ∧ heap x = m x) :
    Witnessed p J heap wit items where
  rows := h.rows.kept fun off n inner => read_kept (P := I) (fun x mem => (same x mem).2)
    ((h.table.mono fun _ s => s.2).field off n inner)
  table := h.table.mono fun x s => ⟨s.1, (same x s.2).1⟩
  lined := h.lined
  bytes x mem := loose_kept (h.bytes x mem) same

/-- The items below the first ones. -/
theorem Witnessed.below (h : Witnessed p I m wit (front ++ rest)) : Witnessed p I m wit rest where
  rows := h.rows.below
  table := by
    have := h.table.field 0 (24 * rest.length) (by rw [List.length_append]; omega)
    rwa [show wit + BitVec.ofNat 64 0 = wit from BitVec.add_zero _] at this
  lined := h.lined
  bytes x mem := h.bytes x (List.mem_append_right _ mem)

/-- The lengths of the items, in the order of the rows. -/
def lengths (items : List Item) (j : Nat) : Nat := (items.reverse.map (·.bytes.length)).getD j 0

/-- The second word of each row is a length. -/
theorem Rows.sizes (h : Rows m array items) : ∀ j < items.length,
    readLE m (array + word (24 * j) + 8) 8 = word (lengths items j) := by
  induction items with
  | nil => exact fun j no => absurd no (Nat.not_lt_zero _)
  | cons x rest ih =>
    intro j lt
    unfold lengths
    rw [List.reverse_cons, List.map_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · rw [List.getD_append _ _ _ _ (by simpa using lt)]
      exact ih h.2 j lt
    · rw [List.getD_append_right _ _ _ _ (by simp)]
      simpa [StackPush.slot] using h.1.2.1

/-- All items are short exactly if all lengths are small. -/
theorem lengths_all {P : Nat → Prop} :
    (∀ j < items.length, P (lengths items j)) ↔ ∀ x ∈ items, P x.bytes.length := by
  unfold lengths
  constructor
  · intro all x mem
    obtain ⟨j, lt, eq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr mem)
    have := all j (by simpa using lt)
    rwa [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, eq] at this
  · intro all j lt
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map]
    exact all _ (List.mem_reverse.mp (List.getElem_mem _))

end BtcLean.Impl.ISA.Loop
