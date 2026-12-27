import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.X86.GrowRows
import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # A full table in btcd's stack methods on x86-64

  A push to a full table asks growslice for a longer one. Then the method stores
  the new address and the new capacity in the header of the stack. After that the
  proofs for a table with room apply to the new table.

  Checked claims:
  * After growslice the new table starts with the old items, and the header does
    not know it yet.
  * After the two stores of the method, the stack has its items in the new table.
  * Writes to a table that was free at the entry are no change for the caller.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds Rows ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory that a method may change if it can move the table: also the address and the
capacity in the header. -/
def wides (stk main : Word) (slots : Nat) : List (Word × Nat) := (stk, 24) :: ranges stk main slots

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs qs : List (Word × Nat)}
  {sp g stk main new ret : Word} {depth d slots cap cost n : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l l' : Fields} {xs : List Item} {u : State} {post : State → Prop}

/-- The items keep their contents when the whole table moves. -/
theorem rows_moved (h : Rows m main n xs)
    (same : ∀ i, i < 24 * (n + xs.length) → heap (new + word i) = m (main + word i)) :
    Rows heap new n xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at same
    refine ⟨h.1.moved fun i hi => ?_, ih h.2 fun i hi => same i (by omega)⟩
    have eq := same (24 * (n + xs.length) + i) (by omega)
    simp only [slot, word, BitVec.ofNat_add, BitVec.add_assoc] at eq ⊢
    exact eq

/-- Changes of memory that was free at the entry are no changes for the caller. -/
theorem Stage.shed (b : Stage p H L (qs ++ rs) sp g depth I start first l cost m)
    (free : ∀ q ∈ qs, (∃ r ∈ rs, Inside q r) ∨ ∀ i, i < q.2 → ¬H.live first (q.1 + word i)) :
    Stage p H L rs sp g depth I start first l cost m where
  kept := b.kept
  effect := { b.effect with
    kept := fun x safe away => b.effect.kept x safe fun q mem => by
      rw [List.append_assoc] at mem
      rcases List.mem_append.mp mem with mem | mem
      · rcases free q mem with ⟨r, one, inner⟩ | free
        · exact inner.outside (away r (List.mem_append_left _ one))
        by_contra! hit
        obtain ⟨i, lt, rfl⟩ := Hits.offset (r := q) hit
        exact free i lt safe.live
      · exact away q mem }

/-- After growslice: the stack still has its old table, and a longer one with the same items is
ready at `new`. -/
structure Regrown (p : Permissions) (H : GoHeap) (L : Layout) (rs : List (Word × Nat))
    (sp g : Word) (depth : Nat) (I : Word → Prop) (start first : Memory) (stk main : Word)
    (slots : Nat) (new : Word) (cap : Nat) (l : Fields) (cost : Nat) (xs : List Item)
    (m : Memory) : Prop where
  /-- The old stack. -/
  stage : StackStage p H L rs sp g depth I start first stk main slots l cost xs m
  /-- The new table. -/
  table : GoOwned p H ⟨sp, depth, L.top⟩ I new (24 * cap) m
  /-- It was free at the entry. -/
  free : ∀ i, i < 24 * cap → ¬H.live first (new + word i)
  /-- It is aligned. -/
  lined : new.toNat % 8 = 0
  /-- There is room for some more items. -/
  size : slots + slots / 4 ≤ cap ∧ cap ≤ 2 * slots
  /-- It starts with the rows of the old table. -/
  copied : ∀ i, i < 24 * slots → m (new + word i) = m (main + word i)

/-- A method calls growslice with its full table. -/
theorem StackStage.grow (grows : GrowsRows p lib H d)
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (k : Kept p H L sp g depth I start m l' 0 heap)
    (at_ : Enters btcdAMD64GrowSliceBase ret sp g heap u)
    (text : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (desc : Constant p I start (GoElement.bytes.base, GoElement.bytes.image))
    (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47) (at0 : u.regs 0 = main)
    (size : u.regs 3 = word (slots + 1) ∧ u.regs 1 = word slots ∧ u.regs 7 = 1)
    (type : u.regs 6 = GoElement.bytes.base) (large : 1003 ≤ slots) (small : slots < 2 ^ 30)
    (room : ∀ k ≤ 2 * slots, cost + H.charge (24 * k) ≤ H.room first)
    (avoid : Avoid l' [(0, 40)] L.top) (fits : 40 ≤ L.frame)
    (next : ∀ t cap, Runs ret sp g t → t.regs 3 = word (slots + 1) → t.regs 1 = word cap →
      Regrown p H L rs sp g depth I start first stk main slots (t.regs 0) cap l'
        (cost + H.charge (24 * cap)) xs t.mem → Served p lib post t) :
    Served p lib post u := by
  have before := b.owned.array
  have source : Source p H ⟨sp, depth, L.top⟩ heap main (24 * slots) :=
    .owned (before.after k.effect.grown)
  have left := b.stage.effect.grown.room
  refine grow_rows grows k at_ text deep canonical desc at0 size large small type source
    (fun k le => by have := room k le; omega) avoid fits fun t cap run k2 r3 r1 own moved => ?_
  rw [Nat.zero_add] at k2
  refine next t cap run r3 r1 {
    stage := b.turn k2
    table := own
    free := fun i lt live => moved.fresh.free i lt
      ((b.stage.effect.grown.trans k.effect.grown).live _ live)
    lined := moved.lined
    size := moved.size
    copied := fun i lt => (moved.copied i lt).trans ?_ }
  have safe := before.safe.2 i lt
  exact (k.effect.kept _ safe fun r mem => k.clear (.owned before) r mem i lt).trans
    (k2.effect.kept _ safe fun r mem => k2.clear (.owned before) r mem i lt).symm

/-- The header after the stores of the capacity and of the address. -/
theorem header_read (m : Memory) (stk a c : Word) :
    readLE (storeLE 8 (storeLE 8 m (stk + 16) c) stk a) stk 8 = a ∧
      readLE (storeLE 8 (storeLE 8 m (stk + 16) c) stk a) (stk + 16) 8 = c ∧
      readLE (storeLE 8 (storeLE 8 m (stk + 16) c) stk a) (stk + 8) 8 = readLE m (stk + 8) 8 := by
  have zero : stk + word 0 = stk := BitVec.add_zero stk
  have one := ScriptStack.parts_apart (n := 8) (k := 8) stk (i := 16) (j := 0) (.inr (by decide))
    (by decide)
  have two := ScriptStack.parts_apart (n := 8) (k := 8) stk (i := 8) (j := 0) (.inr (by decide))
    (by decide)
  have three := ScriptStack.parts_apart (n := 8) (k := 8) stk (i := 8) (j := 16) (.inl (by decide))
    (by decide)
  rw [zero] at one two
  exact ⟨Scan.read_eight _ _ _, (one.read_store _ _).trans (Scan.read_eight _ _ _),
    (two.read_store _ _).trans (three.read_store _ _)⟩

/-- After the stores of the address and the capacity the stack is in the new table. -/
theorem Regrown.renewed
    (h : Regrown p H L rs sp g depth I start first stk main slots new cap l cost xs m)
    (header : GoOwned p H ⟨sp, depth, L.top⟩ I stk 24 m) (used : Span (H.live first) stk 24)
    (small : slots < 2 ^ 30) (b : Stage p H L rs sp g depth I start first l' n heap)
    (e : GoEffect p writerAssert H sp [(stk, 24)] 0 m heap)
    (words : readLE heap stk 8 = new ∧ readLE heap (stk + 16) 8 = word cap ∧
      readLE heap (stk + 8) 8 = readLE m (stk + 8) 8) :
    StackStage p H L (ranges stk new cap ++ rs) sp g depth I start first stk new cap l' n xs
      heap := by
  have size := h.size
  have old := h.stage
  have fits := old.holds.room
  have apart := (GoHeap.free_apart h.free used).flip
  have header' := header.after e.grown
  refine ⟨b.widen fun r mem => List.mem_append_right _ mem, {
    fixed := ⟨.owned (by simpa [word] using header'.piece 0 8 (by decide)),
      .owned (header'.piece 16 8 (by decide))⟩
    write := header.write
    count := old.owned.count.after e.grown
    array := h.table.after e.grown
    apart := apart
    lined := ⟨old.owned.lined.1, h.lined⟩
    small := by omega }, {
    table := words.1
    count := words.2.2.trans old.holds.count
    limit := words.2.1
    rows := rows_moved old.holds.rows fun i lt => ?_
    room := by omega }, fun r mem => List.mem_append_left _ mem⟩
  refine (e.kept _ (h.table.safe.2 i (by omega)) fun r mem => ?_).trans (h.copied i (by omega))
  obtain rfl := List.mem_singleton.mp mem
  exact apart i (by omega)

end BtcLean.Impl.ISA.X86
