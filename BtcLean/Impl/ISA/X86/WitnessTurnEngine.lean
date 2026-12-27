import BtcLean.Impl.ISA.LoopAltstack
import BtcLean.Impl.ISA.LoopEngineArea
import BtcLean.Impl.ISA.LoopProgramHeld
import BtcLean.Impl.ISA.LoopSpared
import BtcLean.Impl.ISA.X86.LoopBoard
import BtcLean.Impl.ISA.X86.LoopNextCode
import BtcLean.Impl.ISA.X86.PayToHashEngine
import BtcLean.Impl.ISA.X86.WitnessTurnView

/-!
  # The engine at the end of a script with a witness program on x86-64

  Step clears the altstack at the end of a script. Then its next steps depend on
  the number of the script and on the witness program.

  Checked claims:
  * `programs`: the state of the general loop gives the engine with the list of its
    fields, as the proofs about these steps need it.
  * `board`: this list has all fields that the last part of Step needs.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.PayToHash (movedWords)

/-- The engine after Step has cleared the altstack at the end of a script. The memory
is `heap` now. -/
structure Closed (j : Job) (w : Turn) (heap : Memory) (v : View) (items : List Item) : Prop where
  /-- The items of the main stack. -/
  eq : w.st.stack = items.map Item.bytes
  /-- They are within the limit. -/
  few : items.length ≤ 1000
  /-- They are in the memory. -/
  stack : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items
  /-- The engine with its fields. -/
  engine : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I heap
    j.pl.vm j.pl.main (v.fields j.pl.main)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {vm main : Word} {I : Word → Prop}
  {m heap : Memory} {cost n i cap count room : Nat} {j : Job} {w : Turn} {v : View}
  {table wit prog mark number : Word} {items : List Item} {program : List UInt8}

/-- The fields of the engine at the end of the script. The main stack has `k`
items. -/
def viewOf (j : Job) (heap : Memory) (mark number prog : Word) (i cap length k : Nat) : View where
  flags := Spend.flagWord j.ctx.flags
  inputs := readLE heap (j.pl.vm + word 16) 8
  size := (readLE heap (j.pl.vm + word 24) 8).toNat
  input := i
  mark := mark
  list := j.pl.table
  count := j.pl.count
  limit := cap
  index := j.pl.index
  ordinal := readLE heap (j.pl.vm + word 160) 8
  counted := readLE heap (j.pl.vm + word 376) 8
  items := k
  number := number
  data := prog
  length := length
  room := readLE heap (j.pl.vm + word 408) 8

/-- The engine holds a program of `size` bytes with the version `number`, and the list of
scripts has the capacity `cap`. -/
def Names (vm prog : Word) (size : Nat) (number : Word) (cap : Nat) (m : Memory) : Prop :=
  readLE m (vm + 392) 8 = prog ∧ readLE m (vm + 400) 8 = word size ∧
    readLE m (vm + 384) 8 = number ∧ readLE m (vm + 144) 8 = word cap

/-- The version is zero in this structure. -/
theorem _root_.BtcLean.Impl.ISA.Loop.ProgramHeld.names
    (A : ProgramHeld j w i prog program wit items room cap m) :
    Names j.pl.vm prog program.length 0 cap m :=
  ⟨A.fields.1, A.fields.2.1, A.fields.2.2, A.free.header⟩

/-- The end of a script of a spend with a witness program, after Step has cleared the
altstack. -/
theorem programs (h : Ready (j.under 256) w m)
    (version : readLE m (j.pl.vm + 80) 2 = 0) (marked : readLE m (j.pl.vm + 82) 1 = mark)
    (V : InputSlice j.p j.pl.vm i wit count room w.I m)
    (P : Names j.pl.vm prog program.length number cap m) (tap : j.pl.tap = 0)
    (rows : j.pl.rows = 1003) (top : 64 ≤ w.a.top) (spent : GoSpent j.H w.a.sp (altWords j.pl) cost
      m heap)
    (none : readLE heap (j.pl.vm + 328) 8 = 0) :
    ∃ its,
      Closed j w heap (viewOf j heap mark number prog i cap program.length its.length) its := by
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨same, list, fields⟩ : (∀ x, w.I x → heap x = m x) ∧
      (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := h.alt_kept spent
  have wide : GoSpent j.H w.a.sp (advanceWords j.pl) cost m heap :=
    spent.wider (fun q mem => by
      simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simp [advanceWords]) le_rfl
  obtain ⟨⟨its, eq, st⟩, -⟩ := h.advance_kept wide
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
  have few : its.length ≤ 1000 := by
    have : w.st.stack.length + w.st.altStack.length ≤ 1000 := h.small
    rw [eq, List.length_map] at this
    omega
  have whole (x : Word) : word x.toNat = x := by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have holds : Segwit.Holds heap j.pl.vm ((viewOf j heap mark number prog i cap program.length
      its.length).fields j.pl.main) := by
    simp only [Segwit.Holds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨(fixed low 0 4 (by decide)).trans
        ((congrArg (readLE m · 4) (BitVec.add_zero j.pl.vm)).trans e.flags), rfl, (whole _).symm,
      (fixed low 72 8 (by decide)).trans V.index.2.1,
      (fixed low 80 2 (by decide)).trans version, (fixed low 82 1 (by decide)).trans marked,
      (part (off := 128) 0 8 list (by decide) (by decide)).trans e.scripts.1,
      (part (off := 128) 8 8 list (by decide) (by decide)).trans e.scripts.2,
      (part (off := 128) 16 8 list (by decide) (by decide)).trans P.2.2.2,
      (part (off := 128) 24 8 list (by decide) (by decide)).trans e.index.1, rfl,
      (fixed (b := 288) (n := 8) (.tail _ (.head _)) 0 8 (by decide)).trans e.main.1, st.1,
      (fixed (b := 304) (n := 24) (.tail _ (.tail _ (.head _))) 0 8 (by decide)).trans
        (e.main.2.trans (congrArg word rows)),
      none, rfl, (part (off := 384) 0 8 fields (by decide) (by decide)).trans P.2.2.1,
      (part (off := 384) 8 8 fields (by decide) (by decide)).trans P.1,
      (part (off := 384) 16 8 fields (by decide) (by decide)).trans P.2.1, rfl,
      (part (off := 384) 40 8 fields (by decide) (by decide)).trans (e.tap.trans tap)⟩
  have source : Source j.p j.H w.a m j.pl.vm 440 :=
    ⟨e.read, h.holds.engine_safe h.frame, h.holds.engine_off h.frame⟩
  have fit : turnLayout.top ≤ 248 + w.a.top := by change 312 ≤ _; omega
  have own {r : Word × Nat} (one : GoOwned j.p j.H w.a w.I r.1 r.2 m) :
      GoOwned j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I r.1 r.2 heap :=
    (one.callee (k := 248) h.frame (by omega) fit).after spent.grown
  refine ⟨its, eq, few, st, {
      whole := (source.callee (k := 248) h.frame.held (by omega) fit).grown spent.grown
      own := fun r mem => own ?_
      table := rows ▸ own (h.holds.owned _ (List.mem_of_getElem? (i := 5) rfl))
      apart := rows ▸ h.holds.rows_engine
      fields := holds
      inside := fun q mem => ?_ }⟩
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

/-- What the last part of Step needs of the engine. -/
theorem board {E : Segwit.Fields} {k : Nat}
    (e : PayToHash.Engine p H a I m vm main E) (write : Span p.writable vm 440)
    (sub : ∀ q ∈ [(152, 8, word n), (160, 8, 0), (376, 8, 0), (136, 8, word k),
      (128, 8, table), (80, 2, 0), (328, 8, 0)], q ∈ E) :
    Board p H a I m vm [(152, 8, word n), (160, 8, 0), (376, 8, 0), (136, 8, word k),
      (128, 8, table), (80, 2, 0), (328, 8, 0)] := by
  have e := e.forget sub
  refine ⟨e.whole, write, fun r mem => ?_, e.fields, e.inside⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact e.part 152 16 (by decide)
  · exact e.part 168 8 (by decide)
  · exact e.part 176 88 (by decide)
  · exact e.part 376 8 (by decide)

end BtcLean.Impl.ISA.X86.WitnessTurn
