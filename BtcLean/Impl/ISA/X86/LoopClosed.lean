import BtcLean.Impl.ISA.LoopAltstack
import BtcLean.Impl.ISA.LoopEngineArea
import BtcLean.Impl.ISA.LoopSpared
import BtcLean.Impl.ISA.X86.LoopBoard
import BtcLean.Impl.ISA.X86.LoopStage

/-!
  # The engine at the end of a script of a P2SH input on x86-64

  Step clears the altstack at the end of a script. Then its next steps depend on
  the number of the script.

  Checked claims:
  * The state of the general loop gives the engine with the list of its fields,
    as the proofs about these steps need it.
  * This list has all fields that the last part of Step needs.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (View movedWords)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {vm main : Word} {I : Word → Prop}
  {m heap : Memory} {cost : Nat} {j : Job} {w : Turn} {v : View}

/-- What the last part of Step needs of the engine. -/
theorem _root_.BtcLean.Impl.ISA.X86.PayToHash.Engine.board {n k : Nat} {table : Word}
    (e : PayToHash.Engine p H a I m vm main (v.fields main)) (write : Span p.writable vm 440)
    (index : v.index = word n) (count : v.count = word k) (list : v.list = table)
    (ordinal : v.ordinal = 0) (counted : v.counted = 0) :
    Board p H a I m vm [(152, 8, word n), (160, 8, 0), (376, 8, 0), (136, 8, word k),
      (128, 8, table), (80, 2, 0), (328, 8, 0)] := by
  have fields : Segwit.Holds m vm [(152, 8, word n), (160, 8, 0), (376, 8, 0), (136, 8, word k),
      (128, 8, table), (80, 2, 0), (328, 8, 0)] := fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (e.holds (152, 8, v.index) (by simp)).trans index
    · exact (e.holds (160, 8, v.ordinal) (by simp)).trans ordinal
    · exact (e.holds (376, 8, v.counted) (by simp)).trans counted
    · exact (e.holds (136, 8, v.count) (by simp)).trans count
    · exact (e.holds (128, 8, v.list) (by simp)).trans list
    · exact e.holds (80, 2, 0) (by simp)
    · exact e.holds (328, 8, 0) (by simp)
  refine ⟨e.whole, write, fun r mem => ?_, fields, fun q mem => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact e.part 152 16 (by decide)
    · exact e.part 168 8 (by decide)
    · exact e.part 176 88 (by decide)
    · exact e.part 376 8 (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The engine after Step has cleared the altstack at the end of a script. The
memory was `m` at the end of the script, and `heap` is the present one. -/
structure Closed (j : Job) (w : Turn) (m heap : Memory) (items : List Item) : Prop where
  /-- The items of the main stack. -/
  eq : w.st.stack = items.map Item.bytes
  /-- They are within the limit. -/
  few : items.length ≤ 1000
  /-- They are in the memory. -/
  stack : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main 1003 items
  /-- The engine with its fields. -/
  engine : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I heap
    j.pl.vm j.pl.main ((viewOf heap j.pl.vm items.length).fields j.pl.main)
  /-- The list of scripts and the index. -/
  list : (viewOf heap j.pl.vm items.length).list = j.pl.table ∧
    (viewOf heap j.pl.vm items.length).count = word j.pl.count ∧
    (viewOf heap j.pl.vm items.length).index = word j.pl.index
  /-- The flags. -/
  flags : (viewOf heap j.pl.vm items.length).flags = Spend.flagWord j.ctx.flags
  /-- The capacity of the list. -/
  limit : (viewOf heap j.pl.vm items.length).limit = readLE m (j.pl.vm + 144) 8
  /-- The saved stack is untouched. -/
  saved : ∀ x, Hits (j.pl.vm + 264, 24) x → heap x = m x

/-- The end of a script of a P2SH input, after Step has cleared the altstack. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.closed (h : Ready (j.under 256) w m)
    (closed : w.st.conditions = [])
    (marked : readLE m (j.pl.vm + 82) 1 = 1) (version : readLE m (j.pl.vm + 80) 2 = 0)
    (plain : readLE m (j.pl.vm + 392) 8 = 0) (tap : j.pl.tap = 0) (top : 64 ≤ w.a.top)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) cost m heap)
    (none : readLE heap (j.pl.vm + 328) 8 = 0) : ∃ items, Closed j w m heap items := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨same, list, program⟩ : (∀ x, w.I x → heap x = m x) ∧
      (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := h.alt_kept spent
  have wide : GoSpent j.H w.a.sp (advanceWords j.pl) cost m heap :=
    spent.wider (fun q mem => by
      simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [advanceWords]) le_rfl
  obtain ⟨⟨items, eq, st⟩, -⟩ := h.advance_kept wide
  obtain ⟨record, -⟩ := h.turn_kept (advance_turn wide)
  have fits := e.read.1
  have rest : ∀ x, Hits (j.pl.vm + 176, 112) x → heap x = m x := by
    refine h.kept_apart spent (.inl (.tail _ (.head _))) fun r mem => ?_
    simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact field_apart fits 176 112 328 8 (by decide) (by decide)
    · exact h.holds.clear (j.pl.vm + 176, 112) (.tail _ (.head _)) _
        (List.mem_of_getElem? (i := 6) rfl)
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  have fixed {b n : Nat} (mem : (j.pl.vm + word b, n) ∈ fixedWords j.pl.vm) (add k : Nat)
      (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (b + add)) k = readLE m (j.pl.vm + word (b + add)) k := by
    have := Taproot.read_kept same ((e.fixed _ mem).field add k inner)
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  have low : (j.pl.vm + word 0, 128) ∈ fixedWords j.pl.vm := by
    rw [show j.pl.vm + word 0 = j.pl.vm from BitVec.add_zero _]
    exact .head _
  have few : items.length ≤ 1000 := by
    have : w.st.stack.length + w.st.altStack.length ≤ 1000 := h.small
    rw [eq, List.length_map] at this
    omega
  have quiet : Quiet j.pl.vm j.pl.main items.length heap := {
    version := (fixed low 80 2 (by decide)).trans version
    marked := (fixed low 82 1 (by decide)).trans marked
    clear := (part (off := 176) 72 8 rest (by decide) (by decide)).trans h.token.1.2.2.2.2
    stack := ⟨(fixed (b := 288) (n := 8) (.tail _ (.head _)) 0 8 (by decide)).trans e.main.1,
      st.1, (fixed (b := 304) (n := 24) (.tail _ (.tail _ (.head _))) 0 8 (by decide)).trans
        e.main.2⟩
    lax := (fixed (b := 304) (n := 24) (.tail _ (.tail _ (.head _))) 8 1 (by decide)).trans
      e.lax.1
    altStack := none
    closed := by
      have := h.holds.record.2.1
      rw [closed] at this
      exact (part (off := 352) 8 8 record (by decide) (by decide)).trans this
    plain := (part (off := 384) 8 8 program (by decide) (by decide)).trans plain
    tap := (part (off := 384) 40 8 program (by decide) (by decide)).trans (e.tap.trans tap) }
  have source : Source j.p j.H w.a m j.pl.vm 440 :=
    ⟨e.read, h.holds.engine_safe h.frame, h.holds.engine_off h.frame⟩
  have fit : turnLayout.top ≤ 248 + w.a.top := by change 312 ≤ _; omega
  have own {r : Word × Nat} (one : GoOwned j.p j.H w.a w.I r.1 r.2 m) :
      GoOwned j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I r.1 r.2 heap :=
    (one.callee (k := 248) h.frame (by omega) fit).after spent.grown
  refine ⟨items, eq, few, st, {
      whole := (source.callee (k := 248) h.frame.held (by omega) fit).grown spent.grown
      own := fun r mem => own ?_
      table := own (h.holds.owned _ (List.mem_of_getElem? (i := 5) rfl))
      apart := h.holds.rows_engine
      fields := quiet.fields
      inside := fun q mem => ?_ },
    ⟨(part (off := 128) 0 8 list (by decide) (by decide)).trans e.scripts.1,
      (part (off := 128) 8 8 list (by decide) (by decide)).trans e.scripts.2,
      (part (off := 128) 24 8 list (by decide) (by decide)).trans e.index.1⟩,
    (fixed low 0 4 (by decide)).trans
      ((congrArg (readLE m · 4) (BitVec.add_zero j.pl.vm)).trans e.flags),
    part (off := 128) 16 8 list (by decide) (by decide), fun x hit => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact h.holds.still (j.pl.vm + 128, 40) (.head _)
    · exact h.advance_own (j.pl.vm + 168, 8) (.tail _ (.tail _ (.head _)))
    · exact h.holds.still (j.pl.vm + 176, 112) (.tail _ (.head _))
    · exact h.holds.owned _ (List.mem_of_getElem? (i := 1) rfl)
    · exact h.advance_own (j.pl.vm + 376, 8) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · revert q
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide
  · refine rest x ((Part.at_ (s := (j.pl.vm + 176, 112)) 88 24 (show 88 + 24 ≤ 112 by decide)) x ?_)
    rwa [show ((j.pl.vm + 176, 112) : Word × Nat).1 + 88 = j.pl.vm + 264 by
      rw [BitVec.add_assoc]; rfl]

end BtcLean.Impl.ISA.X86.Loop
