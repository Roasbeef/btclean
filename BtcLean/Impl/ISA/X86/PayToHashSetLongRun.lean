import BtcLean.Impl.ISA.X86.PayToHashSetLong
import BtcLean.Impl.ISA.X86.PayToHashSetNone

/-!
  # The whole setStack routine for any number of items on x86-64

  Checked claim: every run of the routine replaces the stack by the headers of
  the given array. If they do not fit in the table of the stack, the stack has a
  new table afterwards.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (drop_none)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main src : Word}
  {depth d n cap i rate fee old : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {rs : List (Word × Nat)}

/-- The records that setStack writes if the table can move. -/
abbrev longWrites (vm main : Word) : List (Word × Nat) := [(vm + 288, 24), (main, 24 * 1003)]

/-- The passes from the header `i` to the last one, and the return. -/
theorem long_loop (code : Linked p I start (Set.here, btcdAMD64SetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (grows : GrowsRows p lib H d)
    (body : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (type : Constant p I start (GoElement.bytes.base, GoElement.bytes.image))
    (price : RowPrice H rate) (rich : fee + 3 * n * rate ≤ H.room first) (deep : 8 + d ≤ depth)
    (mine : (vm + 288, 24) ∈ rs) (used : Span (H.live first) (vm + 288) 24)
    (source : Source p H ⟨sp, depth, Set.layout.top⟩ first src (24 * n))
    (far : Clear rs src (24 * n)) (small : n < 2 ^ 29) (canonical : link.toNat < 2 ^ 47)
    (j : Nat) : ∀ (i : Nat) (main : Word) (cap : Nat) (s : State), i + j = n →
      Pass p H sp g depth I start first rs vm src link n rate fee main cap i s →
      Served p lib (fun u => Runs link (sp + word 112) g u ∧ ∃ main cap,
        (cap = 1003 ∨ cap ≤ 2 * n) ∧ n ≤ cap ∧
        Stage p H Set.layout rs sp g depth I start first (Set.saved (vm + 288) src link n)
          (fee + (cap - 1003) * rate) u.mem ∧
        Tabled p H ⟨sp, depth, Set.layout.top⟩ I first rs vm main cap u.mem ∧
        readLE u.mem (vm + 296) 8 = word n ∧ ∀ x, x < n → Copied u.mem first main src x) s := by
  induction j with
  | zero =>
    intro i main cap s eq h
    obtain rfl : i = n := eq
    refine .block (Set.done h.stage.kept (by field_mem) code user h.run h.regs.1 h.regs.2.1
      canonical) fun u ⟨run, same⟩ => .done ⟨run, main, cap, h.bound, h.count.1, ?_⟩
    rw [same]
    exact ⟨h.stage, h.tabled, h.count.2, h.copies⟩
  | succ j next =>
    intro i main cap s eq h
    refine (h.next code user tables grows body type price rich deep mine used source far (by omega)
      small).bind fun u ⟨main, cap, h⟩ => ?_
    exact next (i + 1) main cap u (by omega) h

/-- The stack holds the headers of the array at `src`. Its table is the old one, or it is new since
the memory `m`. -/
structure Filled (p : Permissions) (H : GoHeap) (vm main src : Word) (n : Nat) (m : Memory)
    (table : Word) (cap : Nat) (heap : Memory) : Prop where
  /-- The header of the stack. -/
  header : SliceAt heap (vm + 288) table (word n) (word cap)
  /-- The headers of the items. -/
  copies : ∀ x, x < n → Copied heap m table src x
  /-- The table. A new one is aligned. -/
  place : table = main ∧ cap = 1003 ∨ New p H table (24 * cap) m heap ∧ table.toNat % 8 = 0
  /-- It has room for the items, but not much more. -/
  room : n ≤ cap ∧ 1003 ≤ cap ∧ (cap = 1003 ∨ cap ≤ 2 * n)

/-- With an empty stack, the loop and the return remain. -/
theorem long_rest (code : Linked p I start (Set.here, btcdAMD64SetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (grows : GrowsRows p lib H d)
    (body : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (type : Constant p I start (GoElement.bytes.base, GoElement.bytes.image))
    (price : RowPrice H rate) (rich : fee + 3 * n * rate ≤ H.room first) (deep : 8 + d ≤ depth)
    (used : Span (H.live first) (vm + 288) 24)
    (source : Source p H ⟨sp, depth, Set.layout.top⟩ first src (24 * n))
    (far : Clear (longWrites vm main) src (24 * n)) (small : n < 2 ^ 29)
    (canonical : link.toNat < 2 ^ 47)
    (b : Stage p H Set.layout (longWrites vm main) sp g depth I start first
      (Set.saved (vm + 288) src link n) fee s.mem)
    (t : Tabled p H ⟨sp, depth, Set.layout.top⟩ I first (longWrites vm main) vm main 1003 s.mem)
    (count : readLE s.mem (vm + 296) 8 = word 0) (run : Runs (Set.here + 45) sp g s) :
    Served p lib (fun u => Runs link (sp + word 112) g u ∧ (∃ table cap,
        Filled p H vm main src n first table cap u.mem) ∧
      Stage p H Set.layout (longWrites vm main) sp g depth I start first
        (Set.saved (vm + 288) src link n) (fee + 3 * n * rate) u.mem) s := by
  refine .block (Set.begin b.kept code user run) fun v ⟨run, regs, same⟩ => ?_
  rw [← same] at b count t
  refine (long_loop code user tables grows body type price rich deep (.head _) used source far
    small canonical n 0 main 1003 v (Nat.zero_add n) ⟨b.weaken (Nat.le_add_right _ _), t,
      by omega, run, regs, ⟨by omega, count⟩, fun x lt => absurd lt (Nat.not_lt_zero x)⟩).mono
    fun u ⟨run, table, cap, bound, fits, b, t, count, copies⟩ => ?_
  have less : (cap - 1003) * rate ≤ 3 * n * rate := Nat.mul_le_mul_right _ (by omega)
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have high : vm + 288 + 16 = vm + 304 := BitVec.add_assoc _ _ _
  have large := t.large
  have place : table = main ∧ cap = 1003 ∨
      New p H table (24 * cap) first u.mem ∧ table.toNat % 8 = 0 := by
    rcases t.place with ⟨free, lined⟩ | mem
    · exact .inr ⟨.of_owned t.table free, lined⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    exact .inl (mem.elim (fun one => by omega) fun two => ⟨two.1, by omega⟩)
  have header : SliceAt u.mem (vm + 288) table (word n) (word cap) :=
    ⟨(congrArg (readLE u.mem · 8) (BitVec.add_zero _)).trans t.words.1,
      (congrArg (readLE u.mem · 8) low).trans count,
      (congrArg (readLE u.mem · 8) high).trans t.words.2⟩
  exact ⟨run, ⟨table, cap, header, copies, place, fits, large, bound⟩, b.weaken (by omega)⟩

/-- DropN removes all items. The table stays in place. -/
theorem drop_long (b : Stage p H Set.layout (longWrites vm main) sp g depth I start first
      (Set.saved (vm + 288) src link n) 0 m)
    (t : Tabled p H ⟨sp, depth, Set.layout.top⟩ I first (longWrites vm main) vm main 1003 m)
    (at_ : Enters Drop.here (Set.here + 45) sp g m s)
    (drop : Linked p I start (Drop.here, btcdAMD64DropN)) (needs : StackNeeds p lib H d I start)
    (deep : 208 ≤ depth ∧ 72 + d ≤ depth) (r0 : s.regs 0 = vm + 288) (r3 : s.regs 3 = word old)
    (count : readLE m (vm + 296) 8 = word old) (few : old ≤ 1003)
    (room : H.charge 24 ≤ H.room first) :
    Served p lib (fun u => Runs (Set.here + 45) sp g u ∧ readLE u.mem (vm + 296) 8 = word 0 ∧
      Stage p H Set.layout (longWrites vm main) sp g depth I start first
        (Set.saved (vm + 288) src link n) (H.charge 24) u.mem ∧
      Tabled p H ⟨sp, depth, Set.layout.top⟩ I first (longWrites vm main) vm main 1003 u.mem)
      s := by
  have user := needs.slices.user
  have hidden := at_.hidden b.kept.frame (by omega)
  have tall : 24 ≤ 8 + Set.layout.top := by decide
  have mid : vm + 288 + word 8 = vm + 296 := BitVec.add_assoc _ _ _
  have low : vm + 288 + word 0 = vm + 288 := BitVec.add_zero _
  have high : vm + 288 + word 16 = vm + 304 := BitVec.add_assoc _ _ _
  obtain ⟨e, rfl⟩ : ∃ e, depth = 8 + e := ⟨depth - 8, by omega⟩
  have entry := at_.enter (d := e) b.kept.frame drop le_rfl tall (by decide)
  cases old with
  | zero =>
    have left := b.effect.grown.room
    have more := hidden.grown.room
    refine (drop_none entry drop needs (by omega) r3 (by omega)).bind fun u ⟨back, effect⟩ => ?_
    have k := b.kept.rebase.called at_ (by omega) effect (of_decide_eq_true rfl) (by decide)
    have same (off : Nat) (fits : off + 8 ≤ 24) := k.word (.owned (t.part off fits))
    have one := same 0 (by decide)
    have two := same 8 (by decide)
    have three := same 16 (by decide)
    rw [low] at one
    rw [mid] at two
    rw [high] at three
    exact .done ⟨at_.back back, two.trans count, (b.turn k).weaken (by omega),
      t.after k.effect.grown one three⟩
  | succ old =>
    have ⟨items, same⟩ := items_enter (t.items (by decide)) b.kept at_ le_rfl tall
    have whole := Source.owned t.table
    have slots : Source p H ⟨sp, 8 + e, Set.layout.top⟩ m main (24 * (old + 1)) :=
      ⟨span_front whole.1 (by omega), span_front whole.2.1 (by omega),
        span_front whole.2.2 (by omega)⟩
    refine .block (drop_run entry drop needs.nip user (by omega) r0 r3 (by omega) items
      (same.trans count) (b.kept.passes at_ le_rfl tall slots))
      fun u ⟨back, _, zero, effect⟩ => ?_
    have own : ∀ q ∈ [(vm + 296, 8)], GoOwned p H ⟨sp, 8 + e, Set.layout.top⟩ I q.1 q.2 m :=
      fun q one => by
        obtain rfl := List.mem_singleton.mp one
        exact mid ▸ t.part 8 (by decide)
    have calm : Stage p H Set.layout [(vm + 296, 8)] sp g (8 + e) I start m
        (Set.saved (vm + 288) src link n) 0 m := ⟨b.kept, .refl⟩
    have ⟨out, k⟩ := calm.visit (qs := [(vm + 296, 8)]) at_ (by omega) effect (fun q one => one)
      own (of_decide_eq_true rfl) (by decide)
    have same (off : Nat) (fits : off + 8 ≤ 24)
        (one : DisjointRead (vm + 296) 8 (vm + 288 + word off) 8) :
        readLE u.mem (vm + 288 + word off) 8 = readLE m (vm + 288 + word off) 8 :=
      k.effect.read (Source.owned (t.part off fits)).2.1 fun r mem =>
        (List.mem_cons.mp mem).elim (fun eq => eq ▸ one)
          (b.kept.clear (.owned (t.part off fits)) r)
    have one := same 0 (by decide)
      (by rw [low]; exact .atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide))
    have two := same 16 (by decide)
      (by rw [high]; exact .atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide))
    rw [low] at one
    rw [high] at two
    have inner : ∀ r ∈ [(vm + 296, 8)] ++ Set.layout.area sp,
        ∃ q ∈ longWrites vm main ++ Set.layout.area sp, Inside r q := fun r mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, 8, mid.symm, show 8 + 8 ≤ 24 by decide⟩
      exact ⟨r, List.mem_append_right _ mem, .refl r⟩
    exact .done ⟨at_.back back, zero,
      ⟨k.kept, (b.effect.trans (k.effect.mono inner)).weaken (by omega)⟩,
      t.after out.grown one two⟩

/-- Every run replaces the items of the stack by those of the array. -/
theorem set_long (enter : GoEnter p H depth 40 Set.here btcdAMD64SetStack I start s)
    (code : Linked p I start (Set.here, btcdAMD64SetStack))
    (drop : Linked p I start (Drop.here, btcdAMD64DropN)) (needs : StackNeeds p lib H d I start)
    (tables : Opcodes p I start) (grows : GrowsRows p lib H d)
    (body : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (type : Constant p I start (GoElement.bytes.base, GoElement.bytes.image))
    (price : RowPrice H rate) (deep : 312 ≤ depth ∧ 176 + d ≤ depth)
    (r0 : s.regs 0 = vm + 288) (r3 : s.regs 3 = src) (r1 : s.regs 1 = word n)
    (t : Tabled p H ⟨s.regs 4, depth, 40⟩ I s.mem (longWrites vm main) vm main 1003 s.mem)
    (source : Source p H ⟨s.regs 4, depth, 40⟩ s.mem src (24 * n))
    (far : Clear (longWrites vm main) src (24 * n)) (small : n < 2 ^ 29)
    (count : readLE s.mem (vm + 296) 8 = word old) (few : old ≤ 1003)
    (room : H.charge 24 + 3 * n * rate ≤ H.room s.mem) :
    Served p lib (fun u => Back s u ∧ (∃ table cap,
        Filled p H vm main src n s.mem table cap u.mem) ∧
      GoEffect p writerAssert H (s.regs 4) (longWrites vm main ++ [(s.regs 4 + 8, 32)])
        (H.charge 24 + 3 * n * rate) s.mem u.mem) s := by
  have user := needs.slices.user
  have held := enter.frame.held
  have top : Set.layout.top ≤ 104 + 40 := by decide
  obtain ⟨e, deepE⟩ : ∃ e, depth = 104 + e := ⟨depth - 104, by omega⟩
  have low : vm + 288 + word 8 = vm + 296 := BitVec.add_assoc _ _ _
  have fits : 104 + e ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Set.layout) (d := e)
    (rs := longWrites vm main) enter fits (by decide)
  have source : Source p H ⟨sp, e, Set.layout.top⟩ s.mem src (24 * n) := by
    subst down
    exact source.callee (k := 104) held fits top
  have t : Tabled p H ⟨sp, e, Set.layout.top⟩ I s.mem (longWrites vm main) vm main 1003 s.mem := by
    subst down
    exact { t with
      header := t.header.callee (k := 104) enter.frame fits top
      table := t.table.callee (k := 104) enter.frame fits top }
  have used : Span (H.live s.mem) (vm + 288) 24 := t.header.safe.mono fun _ safe => safe.live
  have finish (u : State) (b : Stage p H Set.layout (longWrites vm main) sp (s.regs 14) e I start
      s.mem (Set.saved (vm + 288) src (readLE s.mem (s.regs 4) 8) n) (H.charge 24) u.mem)
      (t : Tabled p H ⟨sp, e, Set.layout.top⟩ I s.mem (longWrites vm main) vm main 1003 u.mem)
      (count : readLE u.mem (vm + 296) 8 = word 0) (run : Runs (Set.here + 45) sp (s.regs 14) u) :
      Served p lib (fun u => Back s u ∧ (∃ table cap,
        Filled p H vm main src n s.mem table cap u.mem) ∧
      GoEffect p writerAssert H (s.regs 4) (longWrites vm main ++ [(s.regs 4 + 8, 32)])
        (H.charge 24 + 3 * n * rate) s.mem u.mem) u :=
    (long_rest code user tables grows body type price room (by omega) used source far small
      enter.canonical b t count run).mono fun w ⟨run, filled, b⟩ =>
        have ⟨back, effect⟩ := close b run
        ⟨back, filled, effect⟩
  refine .block (Set.enter b.kept code user (by omega) run r0 r3 r1
    (.owned (t.part 8 (by decide)))) fun v ⟨m, k, at_, v0, v3⟩ => ?_
  have same (off : Nat) (fits : off + 8 ≤ 24) := k.word (.owned (t.part off fits))
  have one := same 0 (by decide)
  have two := same 8 (by decide)
  have three := same 16 (by decide)
  rw [show vm + 288 + word 0 = vm + 288 from BitVec.add_zero _] at one
  rw [low] at two
  rw [show vm + 288 + word 16 = vm + 304 from BitVec.add_assoc _ _ _] at three
  have v3 : v.regs 3 = word old := v3.trans ((congrArg (readLE s.mem · 8) low).trans count)
  exact (drop_long (b.turn k) (t.after k.effect.grown one three) at_ drop needs (by omega) v0 v3
    (two.trans count) few (by omega)).bind fun u ⟨run, zero, b, t⟩ => finish u b t zero run

end BtcLean.Impl.ISA.X86.PayToHash
