import BtcLean.Impl.ISA.FrameWords
import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.HandlerGround
import BtcLean.Impl.ISA.LoopKept
import BtcLean.Impl.ISA.LoopStackAfter

/-!
  # A routine that works on btcd's main stack

  The numeric and hash opcodes and the methods PopInt and PushInt read and
  write the main stack of the engine. This module says what such a routine
  knows about the memory, whatever items are on the stack. The layout is the
  same on both architectures.

  Checked claims:
  * The facts survive every step that changes only argument slots, the depth
    of the stack and its rows.
  * A callee gets the same facts.
  * The items below the removed ones stay on the stack.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A routine with the stack area `a` works on the main stack. -/
structure Stage (G : Ground) (a : StackArea) (m : Memory) : Prop where
  /-- The stack area and the inputs. -/
  frame : GoFrame G.p G.H a G.g G.I G.start m
  /-- The engine and the rows are aligned. -/
  lined : G.vm.toNat % 8 = 0 ∧ G.main.toNat % 8 = 0
  /-- The engine can be read. -/
  read : Span G.p.readable G.vm 440
  /-- The words around the depth are inputs. -/
  fixed : Span G.I (G.vm + 288) 8 ∧ Span G.I (G.vm + 304) 24
  /-- The array, its capacity and the mode of the numbers. -/
  header : readLE G.start (G.vm + 288) 8 = G.main ∧ readLE G.start (G.vm + 304) 8 = word G.rows ∧
    readLE G.start (G.vm + 312) 1 = 0
  /-- The array has at least the rows that btcd gives it at first. -/
  wide : 1003 ≤ G.rows ∧ G.rows < 2 ^ 31
  /-- The routine may write the depth. -/
  depth : GoOwned G.p G.H a G.I (G.vm + 296) 8 m
  /-- It may write the rows. -/
  rows : GoOwned G.p G.H a G.I G.main (24 * G.rows) m
  /-- The depth is not one of the rows. -/
  apart : DisjointRead (G.vm + 296) 8 G.main (24 * G.rows)

/-- The parts of the main stack that a routine may change. -/
def home (G : Ground) : List (Word × Nat) := [(G.vm + 296, 8), (G.main, 24 * G.rows)]

/-- The main stack holds these items, and their bytes are inputs. -/
def Items (G : Ground) (items : List Item) (m : Memory) : Prop :=
  Stacked G.p G.I m (G.vm + 296) G.main G.rows items

/-- One new item on the main stack. Its bytes are new, or they belong to the
inputs. -/
def Pushed (G : Ground) (items : List Item) (bytes : List UInt8) (m heap : Memory) : Prop :=
  ∃ (J : Word → Prop) (x : Item), (∀ y, J y → G.H.live heap y ∧ ¬G.H.live m y) ∧
    x.bytes = bytes ∧
    Stacked G.p (fun y => G.I y ∨ J y) heap (G.vm + 296) G.main G.rows (x :: items)

variable {G : Ground} {a : StackArea} {m heap out : Memory} {front rest items : List Item}
  {bytes : List UInt8}
  {cost k d top o n : Nat}

/-- A free byte does not belong to an object of the routine. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.clear {p : Permissions} {H : GoHeap} {I : Word → Prop}
    {o x : Word} (own : GoOwned p H a I o n m) (free : ¬H.live m x) : n ≤ (x - o).toNat := by
  by_contra! inside
  have live := (own.safe.2 _ inside).live
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at live
  exact free live

/-- Two adjacent ranges as one. -/
theorem _root_.BtcLean.Impl.Btcd.RiscV.DisjointRead.join {b c : Word} {l : Nat}
    (one : DisjointRead b n c k) (two : DisjointRead b n (c + word k) l) :
    DisjointRead b n c (k + l) := by
  intro i lt
  by_cases low : i < k
  · exact one i low
  have := two (i - k) (by omega)
  rwa [word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- Writes to a buffer that was free before a stretch belong to the stretch. -/
theorem _root_.BtcLean.Impl.ISA.GoSpent.fill {H : GoHeap} {sp b : Word} {rs : List (Word × Nat)}
    (s : GoSpent H sp rs cost m heap) (free : ∀ i < n, ¬H.live m (b + word i))
    (writes : Changes [(b, n)] heap out) : GoSpent H sp rs cost m out := by
  have apart : ∀ x, H.live m x → out x = heap x := by
    intro x live
    refine writes x fun r one => ?_
    obtain rfl := List.mem_singleton.mp one
    dsimp only
    by_contra! inside
    have bad := free _ inside
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel] at bad
    exact bad live
  exact ⟨s.grown.then fun x mine => apart x (H.self _ _ mine),
    fun x safe off => (apart x safe.live).trans (s.kept x safe off)⟩

namespace Stage

/-- The same facts for a callee whose frame starts `k` bytes lower. -/
theorem callee (h : Stage G a m) (deep : k + d ≤ a.depth)
    (fits : top ≤ k + a.top) (even : k % 8 = 0) :
    Stage G (a.callee k d top) m :=
  { h with
    frame := h.frame.callee deep fits even
    depth := h.depth.callee h.frame deep fits
    rows := h.rows.callee h.frame deep fits }

/-- The same facts with less stack. -/
theorem enter (h : Stage G a m) (deep : d ≤ a.depth) (fits : top ≤ a.top) :
    Stage G ⟨a.sp, d, top⟩ m :=
  { h with
    frame := h.frame.enter deep fits
    depth := h.depth.enter h.frame deep fits
    rows := h.rows.enter h.frame deep fits }

/-- The frame that a routine is about to open below its stack pointer. -/
theorem under {f : Word} {size D : Nat} (h : Stage G ⟨f + word size, D, top⟩ m) (deep : size ≤ D)
    (even : size % 8 = 0) : Span G.p.readable f (size + top) ∧
      Span G.p.writable f (size + top) ∧ f.toNat % 8 = 0 := by
  have c := (h.callee (k := size) (d := 0) (top := size + top) (by dsimp only; omega) le_rfl
    even).frame
  rw [show StackArea.callee ⟨f + word size, D, top⟩ size 0 (size + top) = ⟨f, 0, size + top⟩ from
    congrArg (fun b => (⟨b, 0, size + top⟩ : StackArea)) (BitVec.add_sub_cancel _ _)] at c
  exact ⟨c.held.base c.held.read, c.held.base c.held.write, c.aligned⟩

/-- The goroutine has room for the frame of a callee. -/
theorem guard (h : Stage G a m) (some : 0 < a.depth) :
    RV64.DataAccess G.p.readable (G.g + 16) 8 ∧
      (readLE m (G.g + 16) 8).toNat < a.sp.toNat := by
  have bound := h.frame.bound
  rw [h.frame.read h.frame.guard.2.2]
  exact ⟨⟨h.frame.guard.1, h.frame.guard.2.1⟩, by omega⟩

/-- No input lies in the changed ranges. -/
theorem spare (h : Stage G a m) (fits : o + n ≤ a.top) :
    ∀ x, G.I x → Outside (spots G.vm G.main G.rows (a.sp + word o) n) x := by
  intro x mem r one
  simp only [spots, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact h.frame.spare fits x mem
  · exact h.depth.apart x mem
  exact h.rows.apart x mem

/-- The facts after a step. -/
theorem next (h : Stage G a m)
    (s : GoSpent G.H a.sp (spots G.vm G.main G.rows (a.sp + word o) n) cost m heap)
    (fits : o + n ≤ a.top) :
    Stage G a heap :=
  { h with
    frame := s.frame h.frame (h.spare fits)
    depth := h.depth.after s.grown
    rows := h.rows.after s.grown }

/-- The inputs keep their values. -/
theorem still (h : Stage G a m)
    (s : GoSpent G.H a.sp (spots G.vm G.main G.rows (a.sp + word o) n) cost m heap)
    (fits : o + n ≤ a.top) :
    ∀ x, G.I x → heap x = m x := fun x mem =>
  s.kept x (h.frame.safe x mem) (h.spare fits x mem)

/-- An item whose bytes are inputs is the same at both ends of a stretch. -/
theorem item {b : StackArea} {x : Item} (h : Stage G a m) (later : Stage G b heap)
    (seen : x.At G.p G.I m) : x.At G.p G.I heap :=
  item_kept seen fun y own =>
    ⟨own, (later.frame.same y own).trans (h.frame.same y own).symm⟩

/-- The bytes of the top item. -/
theorem peek {x : Item} (st : Items G (x :: rest) m) : x.At G.p G.I m := st.2.2.2 x (.head _)

/-- After the removal of some items the others are still on the stack. -/
theorem popped (h : Stage G a m)
    (st : Items G (front ++ rest) m)
    (s : GoSpent G.H a.sp [(a.sp + word o, n), (G.vm + 296, 8)] cost m heap) (fits : o + n ≤ a.top)
    (count : readLE heap (G.vm + 296) 8 = word rest.length) :
    Items G rest heap := by
  have few := st.2.1
  rw [List.length_append] at few
  refine ⟨count, by omega, st.2.2.1.below.kept fun off k inner =>
    read_part (b := G.main) (n := 24 * G.rows) (fun x hit => ?_) h.rows.read.1 (by omega),
    fun x mem => item_kept (st.2.2.2 x (List.mem_append_right _ mem)) fun y inp => ⟨inp, ?_⟩⟩
  · obtain ⟨i, lt, rfl⟩ := hit.offset
    refine s.kept _ (h.rows.safe.2 i lt) fun r one => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact h.frame.held.off_high (h.rows.off.2 i lt) fits
    exact h.apart i lt
  refine s.kept y (h.frame.safe y inp) fun r one => h.spare fits y inp r ?_
  simp only [spots, List.mem_cons, List.not_mem_nil, or_false] at one ⊢
  tauto

/-- A step that leaves the G.main stack alone. -/
theorem same (h : Stage G a m)
    (st : Items G items m)
    (s : GoSpent G.H a.sp [(a.sp + word o, n)] cost m heap) (fits : o + n ≤ a.top) :
    Items G items heap := by
  refine h.popped (front := []) st (s.wider (by simp) le_rfl) fits ?_
  exact (s.read h.depth.safe (.single (h.depth.frame h.frame fits))).trans st.1

/-- The number of the items is the word in the engine. -/
theorem slot_in (d : Nat) (few : d < G.rows) (h : Stage G a m) :
    (StackPush.slot G.main d).toNat = G.main.toNat + 24 * d := by
  have := h.rows.read.1
  rw [StackPush.slot, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

end Stage

/-- A push after some steps that took nothing back. -/
theorem Pushed.before (h : Pushed G items bytes heap out) (grown : G.H.Grown cost m heap) :
    Pushed G items bytes m out := by
  obtain ⟨J, x, new, eq, stack⟩ := h
  exact ⟨J, x, fun y mem => ⟨(new y mem).1, fun old => (new y mem).2 (grown.live y old)⟩, eq, stack⟩

end BtcLean.Impl.ISA.Handler
