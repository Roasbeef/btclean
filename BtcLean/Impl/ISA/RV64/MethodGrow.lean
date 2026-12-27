import BtcLean.Impl.ISA.RV64.GrowRows
import BtcLean.Impl.ISA.RV64.MethodStack
import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.StackWides

/-!
  # A full table in btcd's stack methods on RV64

  A push to a full table asks growslice for a longer one. Then the method stores
  the new address and the new capacity in the header of the stack. After that the
  proofs for a table with room apply to the new table.

  Checked claims:
  * After growslice the new table starts with the old items, and the header does
    not know it yet.
  * After the two stores of the method, the stack has its items in the new table.
  * Writes to a table that was free at the entry are no change for the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds Rows ranges rows_moved)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs qs : List (Word × Nat)}
  {sp g stk main new ret : Word} {depth d slots cap cost n : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l l' : Fields} {xs : List Item} {u : State} {post : State → Prop}

/-- The routine may write more ranges. -/
theorem Stage.widen (b : Stage p H L rs sp g depth I start first l cost m)
    (sub : ∀ r ∈ rs, r ∈ qs) : Stage p H L qs sp g depth I start first l cost m where
  kept := b.kept
  effect := b.effect.mono fun r mem => ⟨r, (List.mem_append.mp mem).elim
    (fun one => List.mem_append_left _ (sub r one)) (List.mem_append_right _), .refl r⟩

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
    (at_ : Enters btcdRV64GrowSliceTrampolineBase ret sp g heap u)
    (jump : Linked p I start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (text : Linked p I start (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (desc : Constant p I start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType))
    (deep : d ≤ depth) (even : ret &&& ~~~1 = ret) (at10 : u.regs 10 = main)
    (size : u.regs 11 = word (slots + 1) ∧ u.regs 12 = word slots ∧ u.regs 13 = 1)
    (type : u.regs 14 = btcdRV64ByteSliceTypeBase) (large : 1003 ≤ slots) (small : slots < 2 ^ 30)
    (room : ∀ k ≤ 2 * slots, cost + H.charge (24 * k) ≤ H.room first)
    (avoid : Avoid l' [(8, 40)] L.top) (fits : 48 ≤ L.frame)
    (next : ∀ t cap, Runs ret sp g t → t.regs 11 = word (slots + 1) → t.regs 12 = word cap →
      Regrown p H L rs sp g depth I start first stk main slots (t.regs 10) cap l'
        (cost + H.charge (24 * cap)) xs t.mem → Served p lib post t) :
    Served p lib post u := by
  have before := b.owned.array
  have source : Source p H ⟨sp, depth, L.top⟩ heap main (24 * slots) :=
    .owned (before.after k.effect.grown)
  have now := b.turn k
  have still : Stage p H L [] sp g depth I start heap l' 0 heap := ⟨now.stage.kept, .refl⟩
  refine grow_rows grows still at_ jump text deep even desc at10 size large small type
    source b.owned.lined.2 (fun k le => by
      have := room k le
      have := now.stage.effect.grown.room
      omega) avoid fits fun t cap run s r11 r12 own moved grown => ?_
  rw [Nat.zero_add] at s
  have k2 : Kept p H L sp g depth I start heap l' (H.charge (24 * cap)) t.mem :=
    { s.kept with effect := s.effect }
  have safe (i : Nat) (lt : i < 24 * slots) := before.safe.2 i lt
  refine next t cap run r11 r12 {
    stage := now.turn k2
    table := own
    free := fun i lt live => moved.fresh.free i lt (now.stage.effect.grown.live _ live)
    lined := moved.lined
    size := moved.size
    copied := fun i lt => (moved.copied i lt).trans ?_ }
  exact (k2.effect.kept _ ((safe i lt).grown k.effect.grown) fun r mem =>
    k2.clear source r mem i lt).symm

/-- After the stores of the address and the capacity the stack is in the new table. -/
theorem Regrown.renewed
    (h : Regrown p H L rs sp g depth I start first stk main slots new cap l cost xs m)
    (header : GoOwned p H ⟨sp, depth, L.top⟩ I stk 24 m) (used : Span (H.live first) stk 24)
    (small : slots < 2 ^ 30) (b : Stage p H L rs sp g depth I start first l' n heap)
    (e : GoSpent H sp [(stk, 24)] 0 m heap)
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

end BtcLean.Impl.ISA.RV64.Method
