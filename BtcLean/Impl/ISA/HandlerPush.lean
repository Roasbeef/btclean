import BtcLean.Impl.ISA.HandlerStage

/-!
  # One new item on btcd's main stack

  A push stores the new depth and the three words of a slice record. The item
  can lie in a buffer that the routine has just filled.

  Checked claims:
  * After the four stores the main stack has the new item on top.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {G : Ground} {a : StackArea} {m : Memory} {items : List Item} {x : Item}
  {J : Word → Prop} {b slots main vm : Word} {n d : Nat} {ptr len cap : Word}

/-- The four stores of a push write the slice record. -/
theorem record_written : SliceAt (StackPush.write m vm main d ptr len cap) (StackPush.slot main d)
    ptr len cap := by
  simp (disch := decide) only [SliceAt, StackPush.write, DisjointRead.read_field,
    Scan.read_eight]
  trivial

/-- The row of the new item lies in the array. -/
theorem slot_part (few : d < rows) (wide : rows < 2 ^ 31) :
    Part (StackPush.slot main d, 24) (main, 24 * rows) :=
  Part.at_ (s := (main, 24 * rows)) (word (24 * d)) 24 (by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    dsimp only
    omega)

/-- The four stores change the depth and the rows. -/
theorem write_changes (few : d < rows) (wide : rows < 2 ^ 31) :
    Changes [(vm + 296, 8), (main, 24 * rows)] m (StackPush.write m vm main d ptr len cap) := by
  have one : Changes [(vm + 296, 8), (main, 24 * rows)] m
      (storeLE 8 m (vm + 296) (word (d + 1))) :=
    .store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _
  refine one.trans ((Changes.framed (StackPush.framed m vm main d ptr len cap)
    (rs := [(StackPush.slot main d, 24)]) (.head _)).parts fun r mem => ?_)
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, .tail _ (.head _), slot_part few wide⟩

/-- After the stores the item is on top of the others. -/
theorem Stage.push (e : Stage G a m) (st : Items G items m) (few : items.length < G.rows)
    (seen : x.At G.p (fun y => G.I y ∨ J y) m)
    (off : ∀ y, J y → Outside [(G.vm + 296, 8), (G.main, 24 * G.rows)] y) :
    GoSpent G.H a.sp (spots G.vm G.main G.rows slots n) 0 m (StackPush.write m G.vm G.main
        items.length x.ptr (word x.bytes.length) (word x.cap)) ∧
      Stacked G.p (fun y => G.I y ∨ J y) (StackPush.write m G.vm G.main items.length x.ptr
        (word x.bytes.length) (word x.cap)) (G.vm + 296) G.main G.rows (x :: items) := by
  have writes := write_changes (vm := G.vm) (main := G.main) (m := m) (ptr := x.ptr)
    (len := word x.bytes.length) (cap := word x.cap) few e.wide.2
  have clear : ∀ y, G.I y ∨ J y → Outside [(G.vm + 296, 8), (G.main, 24 * G.rows)] y :=
    fun y mem => mem.elim (fun own r one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact e.depth.apart y own
      exact e.rows.apart y own) (off y)
  have user {o : Word} {k : Nat} (own : GoOwned G.p G.H a G.I o k m) (y : Word)
      (mine : G.H.records y) : k ≤ (y - o).toNat := by
    by_contra! inside
    have bad := (own.safe.2 _ inside).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine
  refine ⟨.plain (fun y mine => writes y fun r one => ?_) fun y _ away => writes y fun r one =>
    away r (.tail _ one), ?_, by simpa using few, ⟨record_written, st.2.2.1.kept
      fun off k inner => StackPush.read ?_ ?_ m _ _ _⟩, fun z mem => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact user e.depth y mine
    exact user e.rows y mine
  · have away : DisjointRead (StackPush.slot G.main items.length) 24 (G.vm + 296) 8 :=
      ((Apart.of_reads (r := (G.main, 24 * G.rows)) e.apart).symm.mono (slot_part few
        e.wide.2)).reads
    rw [StackPush.framed _ _ _ _ _ _ _ _ _ away, Scan.read_eight]
    rfl
  · exact e.apart.field off k (by omega)
  · exact (StackPush.previous G.main few (by have := e.wide.2; omega)).field off k inner
  rcases List.mem_cons.mp mem with rfl | old
  · exact item_kept seen fun y own => ⟨own, writes y (clear y own)⟩
  exact item_kept (st.2.2.2 z old) fun y own => ⟨.inl own, writes y (clear y (.inl own))⟩

end BtcLean.Impl.ISA.Handler
