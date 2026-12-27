import BtcLean.Impl.ISA.RV64.SetStackLongLoop

/-!
  # setStack for any number of items on RV64

  Checked claims:
  * DropN empties the stack first, for each old depth. The table stays in place.
  * Every run of the routine replaces the stack by the headers of the given
    array. If they do not fit in the table of the stack, the stack has a new
    table afterwards.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Refill

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

set_option maxRecDepth 32768

/-- The records that setStack writes if the table can move. -/
abbrev longWrites (st main : Word) : List (Word × Nat) := [(st, 24), (main, 24 * 1003)]

/-- The stack at `st` holds the headers of the array at `src`. Its table is the old one, or it is
new since the memory `m`. -/
structure Filled (p : Permissions) (H : GoHeap) (st main src : Word) (n : Nat) (m : Memory)
    (table : Word) (cap : Nat) (heap : Memory) : Prop where
  /-- The header of the stack. -/
  header : SliceAt heap st table (word n) (word cap)
  /-- The headers of the items. -/
  copies : ∀ x, x < 24 * n → heap (table + word x) = m (src + word x)
  /-- The table. -/
  place : table = main ∧ cap = 1003 ∨ New p H table (24 * cap) m heap
  /-- It is aligned. -/
  lined : table.toNat % 8 = 0
  /-- It has room for the items, but not much more. -/
  room : n ≤ cap ∧ 1003 ≤ cap ∧ cap ≤ 1003 + 2 * n

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link st main src : Word}
  {depth d n rate fee old : Nat} {I : Word → Prop} {start first m : Memory} {s : State}

/-- With an empty stack, the loop and the return remain. -/
theorem long_rest (code : Linked p I start (here, btcdRV64SetStack)) (quiet : Quiet p I start)
    (grows : GrowsRows p lib H d)
    (jump : Linked p I start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (body : Linked p I start (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (type : Constant p I start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType))
    (price : RowPrice H rate) (rich : fee + 3 * n * rate ≤ H.room first) (deep : d ≤ depth)
    (used : Span (H.live first) st 24)
    (source : Source p H ⟨sp, depth, layout.top⟩ first src (24 * n)) (lined : src.toNat % 8 = 0)
    (far : Clear (longWrites st main) src (24 * n)) (small : n < 2 ^ 29)
    (even : link &&& ~~~1 = link)
    (b : Stage p H layout (longWrites st main) sp g depth I start first (saved st src link n) fee
      s.mem)
    (t : Tabled p H ⟨sp, depth, layout.top⟩ I first (longWrites st main) st main 1003 s.mem)
    (count : readLE s.mem (st + 8) 8 = word 0) (run : Runs (here + 52) sp g s) :
    Served p lib (fun u => Runs link (sp + word 112) g u ∧
      (∃ table cap, Filled p H st main src n first table cap u.mem) ∧
      Stage p H layout (longWrites st main) sp g depth I start first (saved st src link n)
        (fee + 3 * n * rate) u.mem) s := by
  refine .block (begin b code run) fun v ⟨run, held, same⟩ => ?_
  rw [← same] at b count t
  refine (long_loop code quiet grows jump body type price rich deep (.head _) used source lined far
    small even n 0 main 1003 v (Nat.zero_add n) ⟨b.weaken (Nat.le_add_right _ _), t,
      by omega, run, held, ⟨by omega, count⟩, fun x lt => absurd lt (Nat.not_lt_zero x)⟩).mono
    fun u ⟨run, table, cap, bound, fits, b, t, count, copies⟩ => ?_
  have less : (cap - 1003) * rate ≤ 3 * n * rate := Nat.mul_le_mul_right _ (by omega)
  have large := t.large
  have place : table = main ∧ cap = 1003 ∨ New p H table (24 * cap) first u.mem := by
    rcases t.place with free | mem
    · exact .inr (.of_owned t.table free)
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    exact .inl (mem.elim (fun one => by omega) fun two => ⟨two.1, by omega⟩)
  have header : SliceAt u.mem st table (word n) (word cap) :=
    ⟨(congrArg (readLE u.mem · 8) (BitVec.add_zero _)).trans t.words.1, count, t.words.2⟩
  exact ⟨run, ⟨table, cap, header, copies, place, t.lined.2, fits, large, bound⟩,
    b.weaken (by omega)⟩

/-- Nothing is left if the number is the depth of the stack. -/
private theorem drops_all {α : Type} (xs : List α) : StackMoves.drops xs.length xs = some [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- DropN removes all items. The table stays in place. -/
theorem drop_long (b : Stage p H layout (longWrites st main) sp g depth I start first
      (saved st src link n) 0 m)
    (t : Tabled p H ⟨sp, depth, layout.top⟩ I first (longWrites st main) st main 1003 m)
    (at_ : Enters Drop.here (here + 52) sp g m s)
    (drop : Linked p I start (Drop.here, btcdRV64DropN)) (needs : StackNeeds p lib H I start)
    (deep : 248 ≤ depth) (r10 : s.regs 10 = st) (r11 : s.regs 11 = word old)
    (count : readLE m (st + 8) 8 = word old) (few : old ≤ 1003)
    (room : H.charge 24 ≤ H.room first) :
    Served p lib (fun u => Runs (here + 52) sp g u ∧ readLE u.mem (st + 8) 8 = word 0 ∧
      Stage p H layout (longWrites st main) sp g depth I start first (saved st src link n)
        (H.charge 24) u.mem ∧
      Tabled p H ⟨sp, depth, layout.top⟩ I first (longWrites st main) st main 1003 u.mem) s := by
  have frame := b.kept.frame
  have tall : 24 ≤ layout.top := by decide
  have entry := at_.enter (d := depth) frame drop le_rfl tall (by decide)
  have left := b.effect.grown.room
  cases old with
  | zero =>
    refine (Drop.drop_none entry drop needs.errors (by omega) (by rw [r11]; decide)
      (by rw [at_.mem]; omega)).bind fun u ⟨back, _, effect⟩ => ?_
    have b' := b.visit (qs := []) at_ effect nofun nofun (of_decide_eq_true rfl) (by decide)
    rw [at_.run.stack, at_.mem] at effect
    have clear (off : Nat) (fits : off + 8 ≤ 24) :
        readLE u.mem (st + word off) 8 = readLE m (st + word off) 8 :=
      effect.read (t.header.safe.field off 8 fits) (.single
        (frame.held.apart (off := 8) (t.header.off.field off 8 fits)
          (show 8 + 16 ≤ 144 by decide)))
    have one := clear 0 (by decide)
    rw [show st + word 0 = st from BitVec.add_zero _] at one
    exact .done ⟨at_.back back, (clear 8 (by decide)).trans count, by simpa using b',
      t.after effect.grown one (clear 16 (by decide))⟩
  | succ old =>
    have ⟨object, xs, size, holds⟩ := t.object (by decide) count few
    have own := object.callee frame (k := 0) (d := depth) (top := 24) (by simp)
      (by simpa using tall)
    rw [show StackArea.callee ⟨sp, depth, layout.top⟩ 0 depth 24 = ⟨sp, depth, 24⟩ from
      congrArg (fun b => (⟨b, depth, 24⟩ : StackArea)) (BitVec.sub_zero _)] at own
    refine (Drop.drop_run (k := old + 1) (main := main) (slots := 1003) (xs := xs) entry drop needs
      deep r10 (by rw [r11]; simp [word]) (by omega) (by omega)
      (by rw [at_.run.stack, at_.mem]; exact own) (by rw [at_.mem]; exact holds)
      (by rw [at_.mem]; omega)).bind fun u ⟨back, out⟩ => ?_
    rw [← size, drops_all] at out
    obtain ⟨-, -, holds', effect⟩ := out
    have b' := b.visit at_ effect (fun q mem => by
      simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, .head _, 8, rfl, show 8 + 8 ≤ 24 by decide⟩
      · exact ⟨_, .tail _ (.head _), .refl _⟩) (fun q mem => by
      simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      exacts [object.count, object.array]) (of_decide_eq_true rfl) (by decide)
    rw [at_.mem] at effect
    exact .done ⟨at_.back back, holds'.count, b'.weaken (Nat.zero_le _),
      t.after effect.grown (holds'.table.trans t.words.1.symm)
        (holds'.limit.trans t.words.2.symm)⟩

/-- Every run replaces the items of the stack by those of the array. -/
theorem set_long (e : GoEnter p H depth 32 here btcdRV64SetStack I start s)
    (code : Linked p I start (here, btcdRV64SetStack))
    (drop : Linked p I start (Drop.here, btcdRV64DropN)) (needs : StackNeeds p lib H I start)
    (quiet : Quiet p I start) (grows : GrowsRows p lib H d)
    (jump : Linked p I start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (body : Linked p I start (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (type : Constant p I start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType))
    (price : RowPrice H rate) (deep : 360 ≤ depth ∧ 112 + d ≤ depth) (r10 : s.regs 10 = st)
    (r11 : s.regs 11 = src) (r12 : s.regs 12 = word n)
    (t : Tabled p H ⟨s.regs 2, depth, 32⟩ I s.mem (longWrites st main) st main 1003 s.mem)
    (source : Source p H ⟨s.regs 2, depth, 32⟩ s.mem src (24 * n)) (lined : src.toNat % 8 = 0)
    (far : Clear (longWrites st main) src (24 * n)) (small : n < 2 ^ 29)
    (count : readLE s.mem (st + 8) 8 = word old) (few : old ≤ 1003)
    (room : H.charge 24 + 3 * n * rate ≤ H.room s.mem) :
    Served p lib (fun u => Back s u ∧
      (∃ table cap, Filled p H st main src n s.mem table cap u.mem) ∧
      GoSpent H (s.regs 2) (longWrites st main ++ [(s.regs 2 + 8, 24)])
        (H.charge 24 + 3 * n * rate) s.mem u.mem) s := by
  have held := e.frame.held
  have top : layout.top ≤ 112 + 32 := by decide
  obtain ⟨c, deepC⟩ : ∃ c, depth = 112 + c := ⟨depth - 112, by omega⟩
  have fits : 112 + c ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := c)
    (rs := longWrites st main) e fits (by decide)
  have source : Source p H ⟨sp, c, layout.top⟩ s.mem src (24 * n) := by
    subst down
    exact source.callee (k := 112) held fits top
  have t : Tabled p H ⟨sp, c, layout.top⟩ I s.mem (longWrites st main) st main 1003 s.mem := by
    subst down
    exact { t with
      header := t.header.callee (k := 112) e.frame fits top
      table := t.table.callee (k := 112) e.frame fits top }
  have used : Span (H.live s.mem) st 24 := t.header.safe.mono fun _ safe => safe.live
  have length := Source.owned (t.header.piece 8 8 (by decide))
  refine .block (enter b code run rfl r10 r11 r12 length t.lined.1)
    fun v ⟨m, b1, k, at_, v10, v11⟩ => ?_
  have clear (off : Nat) (fits : off + 8 ≤ 24) :
      readLE m (st + word off) 8 = readLE s.mem (st + word off) 8 :=
    have part := Source.owned (t.header.piece off 8 fits)
    k.effect.read part.2.1 (k.clear part)
  have one := clear 0 (by decide)
  rw [show st + word 0 = st from BitVec.add_zero _] at one
  have t1 := t.after k.effect.grown one (clear 16 (by decide))
  refine (drop_long b1 t1 at_ drop needs (by omega) v10 (v11.trans count)
    ((clear 8 (by decide)).trans count) few (by omega)).bind fun u ⟨run, zero, b2, t2⟩ => ?_
  exact (long_rest code quiet grows jump body type price room (by omega) used source lined far small
    e.even b2 t2 zero run).mono fun w ⟨run, filled, b⟩ =>
      have ⟨back, effect⟩ := close b run
      ⟨back, filled, effect⟩

end BtcLean.Impl.ISA.RV64.Method.Refill
