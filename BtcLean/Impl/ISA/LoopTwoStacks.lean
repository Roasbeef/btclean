import BtcLean.Impl.ISA.LoopCells
import BtcLean.Impl.ISA.LoopShuffle
import BtcLean.Impl.ISA.StackPass

/-!
  # The two stacks of btcd's engine

  OP_TOALTSTACK and OP_FROMALTSTACK are the only opcodes that use the altstack.

  Checked claims:
  * The contract of the loop gives a function the altstack in the form that the
    stack methods use, and the two stacks do not overlap.
  * A function that passes the top item of one stack to the other one meets the
    contract of the loop for its opcode.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Handler (Items ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Beside Passed ranges)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Opcode ScriptError)
open BtcLean.Script.Interpreter (execute)

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {d top cost : Nat}
  {items alts : List Item}

/-- The altstack holds these items, and their bytes are inputs. -/
def Alts (j : Job) (v : Visit) (alts : List Item) (m : Memory) : Prop :=
  Stacked j.p v.I m (j.pl.vm + 328) j.pl.alt 1000 alts

/-- The fixed words in the header of the altstack are inputs. -/
theorem Given.altFixed (g : Given j v m) :
    Span v.I (j.pl.vm + 320) 8 ∧ Span v.I (j.pl.vm + 320 + 16) 8 := by
  have fixed := g.holds.engine.fixed
  constructor
  · have := (fixed (j.pl.vm + 304, 24) (by simp [fixedWords])).field 16 8 (by simp)
    rwa [show (j.pl.vm + 304, 24).1 + BitVec.ofNat 64 16 = j.pl.vm + 320 from
      BitVec.add_assoc _ _ _] at this
  have := (fixed (j.pl.vm + 336, 16) (by simp [fixedWords])).field 0 8 (by simp)
  rwa [show (j.pl.vm + 336, 16).1 + BitVec.ofNat 64 0 = j.pl.vm + 320 + 16 from
    (BitVec.add_zero _).trans (BitVec.add_assoc j.pl.vm 320 16).symm] at this

/-- The fixed words in the header of the main stack are inputs. -/
theorem Given.mainFixed (g : Given j v m) :
    Span v.I (j.pl.vm + 288) 8 ∧ Span v.I (j.pl.vm + 288 + 16) 8 := by
  have fixed := g.holds.engine.fixed
  refine ⟨fixed (j.pl.vm + 288, 8) (by simp [fixedWords]), ?_⟩
  have := (fixed (j.pl.vm + 304, 24) (by simp [fixedWords])).field 0 8 (by simp)
  rwa [show (j.pl.vm + 304, 24).1 + BitVec.ofNat 64 0 = j.pl.vm + 288 + 16 from
    (BitVec.add_zero _).trans (BitVec.add_assoc j.pl.vm 288 16).symm] at this

/-- An array that a function may write lies outside a header if it lies outside
the count, because the other words of the header are inputs. -/
theorem header_apart {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop}
    {arr stk : Word} {n : Nat} (own : GoOwned p H a I arr n m)
    (fixed : Span I stk 8 ∧ Span I (stk + 16) 8) (count : DisjointRead arr n (stk + 8) 8) :
    DisjointRead arr n stk 24 := by
  intro i hi
  have at_ (off : Nat) (low : off ≤ i) :
      stk + BitVec.ofNat 64 off + BitVec.ofNat 64 (i - off) = stk + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' low]
  rcases Nat.lt_or_ge i 8 with low | low
  · exact own.apart _ (fixed.1.2 i low)
  rcases Nat.lt_or_ge i 16 with high | high
  · have := count (i - 8) (by omega)
    rwa [show stk + 8 = stk + BitVec.ofNat 64 8 from rfl, at_ 8 low] at this
  have := own.apart _ (fixed.2.2 (i - 16) (by omega))
  rwa [show stk + 16 = stk + BitVec.ofNat 64 16 from rfl, at_ 16 high] at this

/-- The object of the altstack at the entry of a function. -/
theorem Given.altOwned (g : Given j v m) (deep : d ≤ v.a.depth) (fits : top ≤ v.a.top) :
    ScriptStack.Owned j.p j.H ⟨v.a.sp, d, top⟩ v.I (j.pl.vm + 320) j.pl.alt 1000 m := by
  have e := g.holds.engine
  have f := g.frame
  have count := g.holds.owned (j.pl.vm + 328, 8) (by simp [cells, openWords])
  have rows := g.holds.owned (j.pl.alt, 24 * 1000) (by simp [cells, openWords])
  have apart := (g.cells_apart (i := 2) (k := 6) rfl rfl (by decide)).reads
  exact .ofParts (f.enter deep fits) (e.read.field 320 24 (by decide))
    (e.write.field 320 24 (by decide)) g.altFixed
    (show j.pl.vm + 328 = j.pl.vm + 320 + 8 from (BitVec.add_assoc j.pl.vm 320 8).symm)
    (count.enter f deep fits)
    (rows.enter f deep fits) apart ⟨by
      have := e.lined.1
      bv_omega, e.lined.2.2⟩ (by decide)

/-- The altstack as the records of a stack method. -/
theorem Given.altHolds (g : Given j v m) (st : Alts j v alts m) :
    ScriptStack.Holds m (j.pl.vm + 320) j.pl.alt 1000 alts :=
  .ofStacked st (show j.pl.vm + 328 = j.pl.vm + 320 + 8 from
    (BitVec.add_assoc j.pl.vm 320 8).symm) g.holds.engine.alt.1 (by
    rw [show j.pl.vm + 320 + 16 = j.pl.vm + 336 from BitVec.add_assoc _ _ _]
    exact g.holds.engine.alt.2)

/-- Changes of the main stack spare the altstack. -/
theorem Given.besideAlt (g : Given j v m) :
    Beside (j.pl.vm + 288) j.pl.main j.pl.rows (j.pl.vm + 320) j.pl.alt 1000 := by
  have count : j.pl.vm + 288 + 8 = j.pl.vm + 296 := BitVec.add_assoc _ _ _
  have count' : j.pl.vm + 320 + 8 = j.pl.vm + 328 := BitVec.add_assoc _ _ _
  have rows := g.holds.owned (j.pl.main, 24 * j.pl.rows) (by simp [cells, openWords])
  constructor <;> intro r mem <;>
    simp only [ranges, count, List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    rcases mem with rfl | rfl
  · exact ScriptStack.parts_apart j.pl.vm (i := 320) (n := 24) (j := 296) (k := 8)
      (.inr (by decide)) (by decide)
  · exact header_apart rows g.altFixed (by
      rw [count']; exact (g.cells_apart (i := 5) (k := 2) rfl rfl (by decide)).reads)
  · exact (g.cells_apart (i := 1) (k := 6) rfl rfl (by decide)).reads
  exact (g.cells_apart (i := 5) (k := 6) rfl rfl (by decide)).reads

/-- Changes of the altstack spare the main stack. -/
theorem Given.besideMain (g : Given j v m) :
    Beside (j.pl.vm + 320) j.pl.alt 1000 (j.pl.vm + 288) j.pl.main j.pl.rows := by
  have count : j.pl.vm + 288 + 8 = j.pl.vm + 296 := BitVec.add_assoc _ _ _
  have count' : j.pl.vm + 320 + 8 = j.pl.vm + 328 := BitVec.add_assoc _ _ _
  have rows := g.holds.owned (j.pl.alt, 24 * 1000) (by simp [cells, openWords])
  constructor <;> intro r mem <;>
    simp only [ranges, count', List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    rcases mem with rfl | rfl
  · exact ScriptStack.parts_apart j.pl.vm (i := 288) (n := 24) (j := 328) (k := 8)
      (.inl (by decide)) (by decide)
  · exact header_apart rows g.mainFixed (by
      rw [count]; exact (g.cells_apart (i := 6) (k := 1) rfl rfl (by decide)).reads)
  · exact (g.cells_apart (i := 2) (k := 5) rfl rfl (by decide)).reads
  exact (g.cells_apart (i := 6) (k := 5) rfl rfl (by decide)).reads

/-- The ranges of the two stacks as cells of the loop. -/
theorem listed_both (v : Visit) :
    ∀ r ∈ [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows), (j.pl.vm + 328, 8), (j.pl.alt, 24 *
      1000)], ∃ k ∈ [1, 5, 2, 6], (cells j.pl v.conds v.room j.ctx.sigVersion)[k]? = some r := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨5, by simp, rfl⟩
  · exact ⟨2, by simp, rfl⟩
  exact ⟨6, by simp, rfl⟩

/-- Changes of the two stacks in terms of the cells of the loop. -/
theorem spent_both {n : Nat}
    (spent : GoSpent j.H v.a.sp (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++
      ranges (j.pl.vm + 320) j.pl.alt 1000 ++ [(v.a.sp + 8, n)]) cost m heap) (fits : n ≤ 40) :
    GoSpent j.H v.a.sp (slots v.a.sp :: [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows),
      (j.pl.vm + 328, 8), (j.pl.alt, 24 * 1000)]) cost m heap := by
  refine spent.mono fun q mem => ?_
  rw [ranges, ranges, show j.pl.vm + 288 + 8 = j.pl.vm + 296 from BitVec.add_assoc _ _ _,
    show j.pl.vm + 320 + 8 = j.pl.vm + 328 from BitVec.add_assoc _ _ _] at mem
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, .tail _ (.head _), .refl _⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl _⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), .refl _⟩
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only [slots]; omega⟩

/-- The same as a bound for all cells. -/
theorem spent_cells {rs : List (Word × Nat)}
    (narrow : GoSpent j.H v.a.sp (slots v.a.sp :: rs) cost m heap) (fee : cost ≤ j.fee)
    (listed : ∀ r ∈ rs, ∃ k ∈ [1, 5, 2, 6],
      (cells j.pl v.conds v.room j.ctx.sigVersion)[k]? = some r) :
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) j.fee m
      heap := by
  refine narrow.wider (fun r mem => ?_) fee
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  obtain ⟨k, _, eq⟩ := listed r mem
  exact .tail _ (List.mem_of_getElem? eq)

/-- A function that leaves items of the two stacks on both of them meets the
contract of the loop. -/
theorem Given.moveBoth {st : ExecState} {ys zs : List Item} {n : Nat} (g : Given j v m)
    (main : Items (ground j v m) items m) (alt : Alts j v alts m)
    (same : st = { v.st with stack := ys.map Item.bytes, altStack := zs.map Item.bytes })
    (sub : ∀ y, y ∈ ys ∨ y ∈ zs → y ∈ items ∨ y ∈ alts)
    (spent : GoSpent j.H v.a.sp (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++
      ranges (j.pl.vm + 320) j.pl.alt 1000 ++ [(v.a.sp + 8, n)]) cost m heap)
    (fits : n ≤ 40) (fee : cost ≤ j.fee) (nil : err = 0)
    (one : ScriptStack.Holds heap (j.pl.vm + 288) j.pl.main j.pl.rows ys)
    (two : ScriptStack.Holds heap (j.pl.vm + 320) j.pl.alt 1000 zs) :
    After j v m (.ok st) err heap := by
  have top := g.area.2.ge
  have narrow := spent_both spent fits
  have wide := spent_cells narrow fee (listed_both v)
  have calm := g.holds.calm g.frame top wide (J := fun _ => False) nofun
  have kept (y : Item) (mem : y ∈ ys ∨ y ∈ zs) : y.At j.p (fun x => v.I x ∨ False) heap :=
    (sub y mem).elim (fun mem => item_kept (main.2.2.2 y mem) calm.1)
      fun mem => item_kept (alt.2.2.2 y mem) calm.1
  subst same
  refine ⟨wide, nil, fun _ => False, v.conds, v.room, nofun, .inl ⟨rfl, rfl⟩, ?_⟩
  exact g.holds.rebuild [1, 5, 2, 6] calm
    (fun i q at_ ne => (g.holds.others g.frame top narrow [1, 5, 2, 6] (listed_both v) at_ ne).1)
    (fun r mem => owned_joined (g.holds.owned r mem) narrow.grown nofun)
    (.inr ⟨ys, rfl, one.stacked (BitVec.add_assoc j.pl.vm 288 8).symm
      fun y mem => kept y (.inl mem)⟩)
    (.inr ⟨zs, rfl, two.stacked (BitVec.add_assoc j.pl.vm 320 8).symm
      fun y mem => kept y (.inr mem)⟩)
    (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩)
    (.inl ⟨by decide, by decide, rfl, rfl⟩)

/-- The rules of the two opcodes. -/
theorem alt_rules (ctx : Context) (data : List UInt8) (next : Nat) (st : ExecState) :
    execute ctx data next (Opcode.ofByte 107) st = (match st.stack with
      | [] => .error .invalidStackOperation
      | x :: rest => .ok { st with stack := rest, altStack := x :: st.altStack }) ∧
    execute ctx data next (Opcode.ofByte 108) st = (match st.altStack with
      | [] => .error .invalidAltstackOperation
      | x :: rest => .ok { st with stack := x :: st.stack, altStack := rest }) := by
  rw [show Opcode.ofByte 107 = .toAltStack by decide,
    show Opcode.ofByte 108 = .fromAltStack by decide]
  constructor <;> rfl

/-- OP_TOALTSTACK passes the top item of the main stack to the altstack. -/
theorem Given.toAlt {n : Nat} (g : Given j v m) (op : v.op = 107)
    (main : Items (ground j v m) items m) (alt : Alts j v alts m)
    (bytes : v.st.stack = items.map Item.bytes) (bytes' : v.st.altStack = alts.map Item.bytes)
    (fits : n ≤ 40) (fee : cost ≤ j.fee)
    (run : Passed j.H v.a.sp (j.pl.vm + 288) j.pl.main j.pl.rows (j.pl.vm + 320) j.pl.alt 1000 n
      cost m err heap items alts) :
    After j v m (opcodeRule j.ctx v.op v.data.bytes v.next v.st) err heap := by
  have ⟨spent, out⟩ := run
  rw [(g.executed (by rw [op]; decide)).2, op, (alt_rules _ _ _ _).1, bytes]
  cases items with
  | nil => exact ⟨spent_cells (spent_both spent fits) fee (listed_both v), out⟩
  | cons x rest =>
    refine g.moveBoth main alt (by rw [bytes']; rfl) (fun y mem => ?_) spent fits fee out.1 out.2.1
      out.2.2
    simp only [List.mem_cons] at mem ⊢
    tauto

/-- OP_FROMALTSTACK passes the top item of the altstack to the main stack. -/
theorem Given.fromAlt {n : Nat} (g : Given j v m) (op : v.op = 108)
    (main : Items (ground j v m) items m) (alt : Alts j v alts m)
    (bytes : v.st.stack = items.map Item.bytes) (bytes' : v.st.altStack = alts.map Item.bytes)
    (fits : n ≤ 40) (fee : cost ≤ j.fee)
    (run : Passed j.H v.a.sp (j.pl.vm + 320) j.pl.alt 1000 (j.pl.vm + 288) j.pl.main j.pl.rows n
      cost m err heap alts items) :
    After j v m (opcodeRule j.ctx v.op v.data.bytes v.next v.st) err heap := by
  have ⟨spent, out⟩ := run
  have spent : GoSpent j.H v.a.sp (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++
      ranges (j.pl.vm + 320) j.pl.alt 1000 ++ [(v.a.sp + 8, n)]) cost m heap :=
    spent.mono fun q mem => ⟨q, by simp only [List.mem_append] at mem ⊢; tauto, .refl q⟩
  rw [(g.executed (by rw [op]; decide)).2, op, (alt_rules _ _ _ _).2, bytes']
  cases alts with
  | nil => exact ⟨spent_cells (spent_both spent fits) fee (listed_both v), out⟩
  | cons x rest =>
    refine g.moveBoth main alt (by rw [bytes]; rfl) (fun y mem => ?_) spent fits fee out.1 out.2.2
      out.2.1
    simp only [List.mem_cons] at mem ⊢
    tauto

end BtcLean.Impl.ISA.Loop
