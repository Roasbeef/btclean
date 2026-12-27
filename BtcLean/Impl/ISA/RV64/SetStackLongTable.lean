import BtcLean.Impl.ISA.GoFrameLift
import BtcLean.Impl.ISA.RV64.GrowRowsTable
import BtcLean.Impl.ISA.RV64.MethodStack

/-!
  # The table of the stack during setStack on RV64

  The table is the one of the caller until it is full. Then each new table takes
  its place.

  Checked claims:
  * The table stays in place across every step that spares it.
  * After a call of growslice the new table is one that the routine may write.
  * A routine can store to a new object or to a record that it may write.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

/-- What a longer table costs at most, with `rate` bytes for each new row. -/
def RowPrice (H : GoHeap) (rate : Nat) : Prop :=
  (∀ n cap, 1003 ≤ n → n + n / 4 ≤ cap → cap ≤ 2 * n → H.charge (24 * cap) ≤ (cap - n) * rate) ∧
    ∀ k, H.charge (24 * k) ≤ (k + 1) * rate

/-- The stack at `st` has its table at `main` with room for `cap` items. The routine may write the
table: it is new since the memory `first`, or it is one of the records `rs`. -/
structure Tabled (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (first : Memory)
    (rs : List (Word × Nat)) (st main : Word) (cap : Nat) (m : Memory) : Prop where
  /-- The header of the stack. -/
  header : GoOwned p H a I st 24 m
  /-- Its address and its capacity. -/
  words : readLE m st 8 = main ∧ readLE m (st + 16) 8 = word cap
  /-- The table. -/
  table : GoOwned p H a I main (24 * cap) m
  /-- Both are aligned. -/
  lined : st.toNat % 8 = 0 ∧ main.toNat % 8 = 0
  /-- The routine may write the table. -/
  place : (∀ x, x < 24 * cap → ¬H.live first (main + word x)) ∨ (main, 24 * cap) ∈ rs
  /-- The header is no part of it. -/
  apart : DisjointRead st 24 main (24 * cap)
  /-- It never gets shorter. -/
  large : 1003 ≤ cap

variable {p : Permissions} {H : GoHeap} {a : StackArea} {L : Layout} {I : Word → Prop}
  {rs : List (Word × Nat)} {st main new sp g o b v base pc : Word}
  {cap cost n depth size : Nat} {start first m heap out : Memory} {l : Fields}
  {code : Array (BitVec 8)} {r : Nat → Word} {post : State → Prop}

namespace Tabled

/-- Steps that spare the address and the capacity keep the table in place. -/
theorem after (h : Tabled p H a I first rs st main cap m) (grown : H.Grown cost m heap)
    (one : readLE heap st 8 = readLE m st 8)
    (two : readLE heap (st + 16) 8 = readLE m (st + 16) 8) :
    Tabled p H a I first rs st main cap heap :=
  { h with
    header := h.header.after grown
    words := ⟨one.trans h.words.1, two.trans h.words.2⟩
    table := h.table.after grown }

/-- The routine can load the header of the stack. -/
theorem loads (h : Tabled p H a I first rs st main cap m) :
    DataAccess p.readable st 8 ∧ DataAccess p.readable (st + 8) 8 ∧
      DataAccess p.readable (st + 16) 8 :=
  ⟨⟨h.lined.1, by simpa [word] using h.header.read.field 0 8 (by decide)⟩,
    ⟨lined_add h.lined.1 (by decide), h.header.read.field 8 8 (by decide)⟩,
    ⟨lined_add h.lined.1 (by decide), h.header.read.field 16 8 (by decide)⟩⟩

/-- A new table that the routine has stored in the header. -/
theorem renew (header : GoOwned p H a I st 24 m) (even : st.toNat % 8 = 0)
    (fresh : New p H new (24 * cap) first m) (own : GoOwned p H a I new (24 * cap) m)
    (lined : new.toNat % 8 = 0) (used : Span (H.live first) st 24) (large : 1003 ≤ cap)
    (grown : H.Grown cost m heap)
    (words : readLE heap st 8 = new ∧ readLE heap (st + 16) 8 = word cap) :
    Tabled p H a I first rs st new cap heap where
  header := header.after grown
  words := words
  table := own.after grown
  lined := ⟨even, lined⟩
  place := .inl fresh.free
  apart := (GoHeap.free_apart fresh.free used).flip
  large := large

end Tabled

/-- A write to an object that was free at the start is not visible. -/
theorem _root_.BtcLean.Impl.ISA.GoSpent.fresh (h : GoSpent H sp rs cost m heap)
    (free : ∀ i, i < n → ¬H.live m (o + word i)) (writes : Changes [(o, n)] heap out) :
    GoSpent H sp rs cost m out where
  grown := h.grown.then fun x mine => GoHeap.free_spare free writes x (H.self m x mine)
  kept x safe off := (GoHeap.free_spare free writes x safe.live).trans (h.kept x safe off)

/-- Writes to several objects of the routine cost nothing. -/
theorem _root_.BtcLean.Impl.ISA.GoSpent.writes (h : Changes rs m heap)
    (own : ∀ q ∈ rs, GoOwned p H a I q.1 q.2 m) : GoSpent H a.sp rs 0 m heap :=
  .plain (fun x mine => h x fun q mem => (own q mem).records mine) fun x _ off => h x off

/-- A store of the routine to an object that is new, or that it may write. -/
theorem Stage.fill (b' : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (place : (∀ i, i < size → ¬H.live first (o + word i)) ∨ (o, size) ∈ rs) (j : Nat)
    (at_ : b = o + word j) (fits : j + 8 ≤ size) (lined : b.toNat % 8 = 0)
    (run : ∀ q, q = storeLE 8 m b v → Stage p H L rs sp g depth I start first l cost q →
      GoSpent H sp [(o, size)] 0 m q → Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable b 8 ∧ CheckedArrives p ⟨pc, r, storeLE 8 m b v⟩ post := by
  rcases place with free | listed
  · subst at_
    have writes : Changes [(o, size)] m (storeLE 8 m (o + word j) v) :=
      .store (List.mem_singleton_self _) fits rfl _ _
    have e := own.spend writes
    have wide : Stage p H L ((o, size) :: rs) sp g depth I start first l cost m :=
      { b' with effect := b'.effect.wider (fun r mem => .tail _ mem) le_rfl }
    have next := wide.step e (fun q one => ⟨q, by simp_all, .refl q⟩)
      fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
    exact ⟨⟨lined, own.write.field _ _ fits⟩, run _ rfl ⟨next.kept, b'.effect.fresh free writes⟩ e
      (text.now next.kept.frame)⟩
  · exact b'.poke text own ⟨_, listed, .refl _⟩ j at_ fits lined run

end BtcLean.Impl.ISA.RV64.Method
