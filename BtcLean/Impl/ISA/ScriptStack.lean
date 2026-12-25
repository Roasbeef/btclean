import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.StackPush

/-!
  # A btcd script stack in memory

  btcd keeps the data stack and the alternate stack in the same Go type. The
  object starts with a slice header, and the slice is an array of slice
  records, one for each item. The array has spare slots, so a push does not
  move it. This module states what the object holds for a list of items, with
  the top of the stack at the head, as the Script rules have it.

  Checked claims:
  * Steps that spare the used slots keep every item.
  * A shorter length removes the top item, and a stored record with a longer
    length adds one.
  * A block of records that moves to other slots holds the same items there.
-/

namespace BtcLean.Impl.ISA.ScriptStack

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The slice record of an item. -/
def Record (m : Memory) (a : Word) (x : Item) : Prop :=
  SliceAt m a x.ptr (word x.bytes.length) (word x.cap)

/-- The slots from `d` upwards hold the records of the items. The last item is
in the slot `d`. -/
def Rows (m : Memory) (main : Word) (d : Nat) : List Item → Prop
  | [] => True
  | x :: xs => Record m (slot main (d + xs.length)) x ∧ Rows m main d xs

/-- The stack object at `stk` holds the items. Its array starts at `main` and
has the stated number of slots. -/
structure Holds (m : Memory) (stk main : Word) (slots : Nat) (xs : List Item) : Prop where
  /-- The address of the array. -/
  table : readLE m stk 8 = main
  /-- The number of items. -/
  count : readLE m (stk + 8) 8 = word xs.length
  /-- The number of slots. -/
  limit : readLE m (stk + 16) 8 = word slots
  /-- The items. -/
  rows : Rows m main 0 xs
  /-- The items fit in the array. -/
  room : xs.length ≤ slots

/-- A routine may change the length and the array of the stack. It may also
store the address and the size of the array, but only the same values, because
other code relies on them. -/
structure Owned (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop)
    (stk main : Word) (slots : Nat) (m : Memory) : Prop where
  /-- The address and the size of the array. -/
  fixed : Source p H a m stk 8 ∧ Source p H a m (stk + 16) 8
  /-- The whole header can be written. -/
  write : Span p.writable stk 24
  /-- The number of items. -/
  count : GoOwned p H a I (stk + 8) 8 m
  /-- The array. -/
  array : GoOwned p H a I main (24 * slots) m
  /-- The header lies outside the array. -/
  apart : DisjointRead stk 24 main (24 * slots)
  /-- Both are aligned. -/
  lined : stk.toNat % 8 = 0 ∧ main.toNat % 8 = 0
  /-- The length of the stack is a signed 32-bit number. -/
  small : slots < 2 ^ 31

/-- The memory that a stack routine may change. -/
def ranges (stk main : Word) (slots : Nat) : List (Word × Nat) :=
  [(stk + 8, 8), (main, 24 * slots)]

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop}
  {start m heap : Memory} {stk main g sp : Word} {slots d e k n top cost : Nat} {x : Item}
  {xs ys : List Item} {rs : List (Word × Nat)}

/-- The part of an effect that does not mention the runtime's assertion cache. -/
theorem _root_.BtcLean.Impl.ISA.GoEffect.spent {C : GoAssert}
    (e : GoEffect p C H sp rs cost m heap) : GoSpent H sp rs cost m heap := ⟨e.grown, e.kept⟩

/-- A later slot. -/
theorem slot_add (main : Word) (d i : Nat) : slot main d + word (24 * i) = slot main (d + i) := by
  rw [slot, slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.mul_add]

/-- The array starts with the slot zero. -/
theorem slot_zero (main : Word) : slot main 0 = main := BitVec.add_zero main

/-- Two parts of one small object do not overlap. -/
theorem parts_apart (b : Word) {i j : Nat} (order : i + n ≤ j ∨ j + k ≤ i)
    (small : i + n < 2 ^ 63 ∧ j + k < 2 ^ 63) : DisjointRead (b + word j) k (b + word i) n := by
  intro x hx
  rw [word, word, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Equal bytes give equal numbers, also at two places. -/
theorem read_moved {b c : Word} (same : ∀ i, i < n → heap (b + word i) = m (c + word i)) :
    readLE heap b n = readLE m c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun i hi => same i (by omega)]
    exact congrArg (fun b' : BitVec 8 => readLE m c n ||| (b'.zeroExtend 64 <<< (8 * n)))
      (same n (Nat.lt_succ_self n))

/-- A record keeps its contents when its bytes move. -/
theorem Record.moved {b c : Word} (h : Record m c x)
    (same : ∀ i, i < 24 → heap (b + word i) = m (c + word i)) : Record heap b x := by
  have part (off : Nat) (fits : off + 8 ≤ 24) :
      readLE heap (b + word off) 8 = readLE m (c + word off) 8 := read_moved fun i hi => by
    have eq := same (off + i) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at eq
  exact ⟨(part 0 (by decide)).trans h.1, (part 8 (by decide)).trans h.2.1,
    (part 16 (by decide)).trans h.2.2⟩

/-- The items keep their contents when the block of records moves. -/
theorem Rows.moved (h : Rows m main d xs)
    (same : ∀ i, i < 24 * xs.length → heap (slot main e + word i) = m (slot main d + word i)) :
    Rows heap main e xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at same
    refine ⟨h.1.moved fun i hi => ?_, ih h.2 fun i hi => same i (by omega)⟩
    have eq := same (24 * xs.length + i) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← word, slot_add,
      slot_add] at eq

/-- The records of two blocks, one after the other. -/
theorem rows_append :
    Rows m main d (xs ++ ys) ↔ Rows m main (d + ys.length) xs ∧ Rows m main d ys := by
  induction xs with
  | nil => simp [Rows]
  | cons x xs ih =>
    rw [List.cons_append, Rows, Rows, ih, List.length_append, and_assoc,
      show d + (xs.length + ys.length) = d + ys.length + xs.length by omega]

/-- An item disappears when the records above it move down by one slot. -/
theorem Rows.close {hi lo : List Item} (h : Rows m main 0 (hi ++ x :: lo))
    (moved : ∀ i, i < 24 * hi.length →
      heap (slot main lo.length + word i) = m (slot main (lo.length + 1) + word i))
    (low : ∀ i, i < 24 * lo.length → heap (main + word i) = m (main + word i)) :
    Rows heap main 0 (hi ++ lo) := by
  obtain ⟨high, -, rest⟩ := rows_append.mp h
  rw [List.length_cons] at high
  refine rows_append.mpr ⟨?_, rest.moved (by simpa only [slot_zero] using low)⟩
  rw [Nat.zero_add] at high ⊢
  exact high.moved moved

/-- The items keep their contents during steps that spare their slots. -/
theorem Rows.after (h : Rows m main d xs) (e : GoSpent H sp rs cost m heap)
    (safe : Span (H.Safe sp m) (slot main d) (24 * xs.length))
    (clear : Clear rs (slot main d) (24 * xs.length)) : Rows heap main d xs :=
  h.moved fun i hi => e.kept _ (safe.2 i hi) fun r mem => clear r mem i hi

/-- A part of an object that a routine may write. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.piece {o : Word} (h : GoOwned p H a I o n m) (off k : Nat)
    (fits : off + k ≤ n) : GoOwned p H a I (o + word off) k m where
  read := h.read.field off k fits
  write := h.write.field off k fits
  safe := h.safe.field off k fits
  off := h.off.field off k fits
  apart := fun x mem => by
    have far := h.apart x mem
    have one : DisjointRead o n x 1 := fun j hj => by
      obtain rfl : j = 0 := by omega
      rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero x]
    simpa using one.storeField off k fits 0 Nat.one_pos

namespace Owned

/-- The object after some steps. -/
theorem after (h : Owned p H a I stk main slots m) (e : H.Grown cost m heap) :
    Owned p H a I stk main slots heap :=
  have still {b : Word} {k : Nat} (h : Source p H a m b k) : Source p H a heap b k :=
    ⟨h.1, h.2.1.mono fun _ s => s.grown e, h.2.2⟩
  { h with
    fixed := ⟨still h.fixed.1, still h.fixed.2⟩
    count := h.count.after e
    array := h.array.after e }

/-- The object as seen by a callee. -/
theorem callee (h : Owned p H a I stk main slots m) (f : GoFrame p H a g J start m)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Owned p H (a.callee k d top) I stk main slots m :=
  { h with
    fixed := ⟨h.fixed.1.callee f.held deep fits, h.fixed.2.callee f.held deep fits⟩
    count := h.count.callee f deep fits
    array := h.array.callee f deep fits }

/-- A block of slots. -/
theorem block (h : Owned p H a I stk main slots m) (d k : Nat) (fits : d + k ≤ slots) :
    GoOwned p H a I (slot main d) (24 * k) m := h.array.piece (24 * d) (24 * k) (by omega)

/-- One slot. -/
theorem slot (h : Owned p H a I stk main slots m) (fits : d < slots) :
    GoOwned p H a I (slot main d) 24 m := h.block d 1 fits

/-- The header misses every block of slots. -/
theorem away (h : Owned p H a I stk main slots m) (d k : Nat) (fits : d + k ≤ slots) :
    DisjointRead stk 24 (StackPush.slot main d) (24 * k) :=
  h.apart.field (24 * d) (24 * k) (by omega)

/-- The whole header can be read, and the runtime leaves it alone. -/
theorem source (h : Owned p H a I stk main slots m) : Source p H a m stk 24 := by
  have join {P : Word → Prop} (one : Span P stk 8) (two : Span P (stk + 8) 8)
      (three : Span P (stk + 16) 8) : Span P stk 24 := by
    refine ⟨h.write.1, fun i hi => ?_⟩
    have part (off : Nat) {P : Word → Prop} (span : Span P (stk + BitVec.ofNat 64 off) 8)
        (low : off ≤ i) (high : i < off + 8) : P (stk + BitVec.ofNat 64 i) := by
      have byte := span.2 (i - off) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' low] at byte
    rcases Nat.lt_or_ge i 8 with low | low
    · exact one.2 i low
    rcases Nat.lt_or_ge i 16 with mid | mid
    · exact part 8 two low (by omega)
    exact part 16 three mid (by omega)
  exact ⟨join h.fixed.1.1 h.count.read h.fixed.2.1,
    join h.fixed.1.2.1 h.count.safe h.fixed.2.2.1, join h.fixed.1.2.2 h.count.off h.fixed.2.2.2⟩

end Owned

/-- The used part of the array can be read. -/
theorem Owned.used (h : Owned p H a I stk main slots m) (holds : Holds m stk main slots xs) :
    Source p H a m main (24 * xs.length) := by
  have room := holds.room
  have own := h.block 0 xs.length (by omega)
  rw [slot_zero] at own
  exact .owned own

/-- Two blocks of slots do not overlap. -/
theorem blocks_apart (h : Owned p H a I stk main slots m) {i j : Nat} (order : d + j ≤ e)
    (fits : e + i ≤ slots) : DisjointRead (slot main e) (24 * i) (slot main d) (24 * j) := by
  have small := h.small
  exact parts_apart main (.inl (by omega)) (by omega)

namespace Holds

/-- The stack during steps that spare its header and its items. -/
theorem after (h : Holds m stk main slots xs) (o : Owned p H a I stk main slots m)
    (e : GoSpent H a.sp rs cost m heap) (header : Clear rs stk 24)
    (items : Clear rs main (24 * xs.length)) : Holds heap stk main slots xs where
  table := (e.read o.fixed.1.2.1 (by simpa [word] using header.field 0 8 (by decide))).trans h.table
  count := (e.read o.count.safe (header.field 8 8 (by decide))).trans h.count
  limit := (e.read o.fixed.2.2.1 (header.field 16 8 (by decide))).trans h.limit
  rows := h.rows.after e (by
    have room := h.room
    rw [slot_zero]
    simpa [word] using o.array.safe.field 0 (24 * xs.length) (by omega)) (by rwa [slot_zero])
  room := h.room

/-- Steps that change only the length and some slots keep the address and the
size of the array. -/
theorem _root_.BtcLean.Impl.ISA.ScriptStack.Owned.header (o : Owned p H a I stk main slots m)
    (h : Holds m stk main slots xs) (e : GoSpent H a.sp rs cost m heap)
    (sub : ∀ r ∈ rs, r = (stk + 8, 8) ∨ ∃ d k, r = (slot main d, 24 * k) ∧ d + k ≤ slots) :
    readLE heap stk 8 = main ∧ readLE heap (stk + 16) 8 = word slots := by
  have clear (off : Nat) (apart : off + 8 ≤ 8 ∨ 16 ≤ off) (fits : off + 8 ≤ 24) :
      Clear rs (stk + word off) 8 := fun r mem => by
    rcases sub r mem with rfl | ⟨d, k, rfl, le⟩
    · exact parts_apart stk (j := 8) apart (by omega)
    exact (o.away d k le).flip.field off 8 fits
  have first := clear 0 (.inl (by decide)) (by decide)
  rw [show stk + word 0 = stk from BitVec.add_zero stk] at first
  exact ⟨(e.read o.fixed.1.2.1 first).trans h.table,
    (e.read o.fixed.2.2.1 (clear 16 (.inr le_rfl) (by decide))).trans h.limit⟩

/-- A smaller length removes the top item. -/
theorem pop (h : Holds m stk main slots (x :: xs)) (o : Owned p H a I stk main slots m)
    (e : GoSpent H a.sp [(stk + 8, 8)] cost m heap)
    (count : readLE heap (stk + 8) 8 = word xs.length) : Holds heap stk main slots xs := by
  have room := h.room
  rw [List.length_cons] at room
  have ⟨table, limit⟩ := o.header h e fun r mem => .inl (List.mem_singleton.mp mem)
  exact {
    table, count, limit
    rows := h.rows.2.after e (by
      rw [slot_zero]
      simpa [word] using o.array.safe.field 0 (24 * xs.length) (by omega))
      (.single ((o.away 0 xs.length (by omega)).storeField 8 8 (by decide)))
    room := by omega }

/-- The record of the top item. -/
theorem head (h : Holds m stk main slots (x :: xs)) : Record m (slot main xs.length) x := by
  simpa using h.rows.1

/-- A new record and a larger length add an item. -/
theorem push (h : Holds m stk main slots xs) (o : Owned p H a I stk main slots m)
    (e : GoSpent H a.sp [(stk + 8, 8), (slot main xs.length, 24)] cost m heap)
    (count : readLE heap (stk + 8) 8 = word (xs.length + 1))
    (item : Record heap (slot main xs.length) x) (room : xs.length < slots) :
    Holds heap stk main slots (x :: xs) := by
  have ⟨table, limit⟩ := o.header h e fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl rfl
    exact .inr ⟨xs.length, 1, List.mem_singleton.mp mem, room⟩
  exact {
    table, count, limit
    rows := by
      refine ⟨by rwa [Nat.zero_add], h.rows.after e (by
        rw [slot_zero]
        simpa [word] using o.array.safe.field 0 (24 * xs.length) (by omega)) fun r mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (o.away 0 xs.length (by omega)).storeField 8 8 (by decide)
      obtain rfl := List.mem_singleton.mp mem
      exact blocks_apart o (i := 1) (by omega) room
    room }

end Holds

end BtcLean.Impl.ISA.ScriptStack
