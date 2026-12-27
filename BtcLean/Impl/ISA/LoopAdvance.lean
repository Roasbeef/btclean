import BtcLean.Impl.ISA.LoopEngineArea
import BtcLean.Impl.ISA.LoopNext
import BtcLean.Impl.ISA.LoopScript

/-!
  # The next script of the list in btcd's loop

  In the default case Step goes on with the next script of the list, on the
  stack that the last one left. It clears the altstack, the number of counted
  opcodes and the position of the last OP_CODESEPARATOR. Then it stores the new
  index and a new tokenizer record. This module does not depend on the
  architecture.

  Checked claims:
  * The changes between two scripts are changes of the loop. They keep the empty
    list of conditionals and the fields for the witness program.
  * After the stores of the default case the loop is ready for the next script,
    with the stack of the last one.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context Token)

/-- The words that may change between two scripts. -/
def turnWords (pl : Place) : List (Word × Nat) :=
  [(pl.vm + 128, 40), (pl.vm + 176, 112), (pl.vm + 168, 8), (pl.vm + 296, 8), (pl.vm + 328, 8),
    (pl.vm + 376, 8), (pl.main, 24 * pl.rows), (pl.alt, 24 * 1000)]

/-- The words that change in the default case. The main stack is not one of
them, and neither is the list of scripts. -/
def advanceWords (pl : Place) : List (Word × Nat) :=
  [(pl.vm + 152, 16), (pl.vm + 176, 112), (pl.vm + 168, 8), (pl.vm + 328, 8), (pl.vm + 376, 8),
    (pl.alt, 24 * 1000)]

/-- The loop for the script with the number `i` in the list. -/
def Job.goto (j : Job) (i : Nat) (text : Word) (cap : Nat) (script : List UInt8) : Job :=
  j.next { j.ctx with script := script } { j.pl with index := i, text := text, cap := cap }

variable {j : Job} {w : Turn} {m heap : Memory} {cost : Nat} {rs : List (Word × Nat)}
  {q : Word × Nat}

/-- An object of the loop that is apart from all changes keeps its bytes. -/
theorem Primed.kept_apart (h : Primed j w m) (spent : GoSpent j.H w.a.sp rs cost m heap)
    (mem : q ∈ stillWords j.pl.vm ∨ q ∈ cells j.pl w.conds w.room j.ctx.sigVersion)
    (away : ∀ r ∈ rs, Apart q r) : ∀ x, Hits q x → heap x = m x := by
  intro x hit
  obtain ⟨o, lt, rfl⟩ := hit.offset
  have safe := mem.elim (fun mem => (h.holds.still q mem).safe)
    fun mem => (h.holds.owned q mem).safe
  refine spent.kept _ (safe.2 o lt) fun r one => ?_
  by_contra! inside
  exact away r one _ hit inside

/-- The fields for the witness program are apart from an object of the loop that is
apart from the words that only the loop changes. -/
theorem Primed.fields_apart (h : Primed j w m) (own : GoOwned j.p j.H w.a w.I q.1 q.2 m)
    (away : ∀ r ∈ stillWords j.pl.vm, Apart r q) : Apart (j.pl.vm + 384, 48) q := by
  have span := h.holds.fields (P := fun x => ¬Hits q x)
    (fun x mem => Nat.not_lt.mpr (own.apart x mem))
    fun r mem => ⟨(h.holds.still r mem).read.1, fun i lt => away r mem _ (hits_offset lt)⟩
  intro x hit
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact span.2 i lt

/-- They keep their bytes if they are apart from all changes. -/
theorem Primed.fields_kept (h : Primed j w m) (spent : GoSpent j.H w.a.sp rs cost m heap)
    (away : ∀ r ∈ rs, Apart (j.pl.vm + 384, 48) r) :
    ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := by
  have span := h.holds.fields h.frame.safe fun r mem => (h.holds.still r mem).safe
  intro x hit
  obtain ⟨o, lt, rfl⟩ := hit.offset
  refine spent.kept _ (span.2 o lt) fun r one => ?_
  by_contra! inside
  exact away r one _ hit inside

/-- The changes between two scripts are changes of the loop. -/
theorem turn_spent (spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap) :
    GoSpent j.H w.a.sp (stretchWords j w) cost m heap := by
  refine spent.wider (fun r mem => ?_) le_rfl
  simp only [turnWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stretchWords, stillWords, cells, openWords]

/-- The changes of the default case are changes between two scripts. -/
theorem advance_turn {pl : Place} {H : GoHeap} {sp : Word}
    (spent : GoSpent H sp (advanceWords pl) cost m heap) :
    GoSpent H sp (turnWords pl) cost m heap := by
  refine ⟨spent.grown, fun x safe away => spent.kept x safe fun r mem => ?_⟩
  simp only [advanceWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have := away (pl.vm + 128, 40) (.head _)
    by_contra! inside
    obtain ⟨o, lt, rfl⟩ := Hits.offset (r := (pl.vm + 152, 16)) inside
    have := hits_offset (a := pl.vm + 128) (n := 40) (i := 24 + o) (by dsimp only at lt; omega)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc pl.vm] at this
    exact absurd this (Nat.not_lt.mpr ‹_›)
  all_goals exact away _ (by simp [turnWords])

/-- Two fields of the engine that do not overlap. -/
theorem field_apart {vm : Word} (_ : vm.toNat + 440 ≤ 2 ^ 64) (off n l k : Nat)
    (inner : off + n ≤ 440 ∧ l + k ≤ 440) (away : off + n ≤ l ∨ l + k ≤ off) :
    Apart (vm + BitVec.ofNat 64 off, n) (vm + BitVec.ofNat 64 l, k) := by
  intro x one two
  unfold Hits at one two
  have := x.isLt
  have := vm.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at one two
  dsimp only at one two
  omega

/-- The words that may change between two scripts are apart from the slice of the
conditionals and from the fields for the witness program. -/
theorem Primed.turn_apart (h : Primed j w m) :
    (∀ r ∈ turnWords j.pl, Apart (j.pl.vm + 352, 24) r) ∧
      ∀ r ∈ turnWords j.pl, Apart (j.pl.vm + 384, 48) r := by
  have fits := h.holds.engine.read.1
  have fields {q : Word × Nat} (mem : q ∈ cells j.pl w.conds w.room j.ctx.sigVersion) :
      Apart (j.pl.vm + 384, 48) q :=
    h.fields_apart (h.holds.owned q mem) fun r one => h.holds.clear r one q mem
  have stack : Apart (j.pl.vm + 352, 24) (j.pl.main, 24 * j.pl.rows) ∧
      Apart (j.pl.vm + 352, 24) (j.pl.alt, 24 * 1000) := by
    · have at_ (i : Nat) (lt : i < 8) :
          i < (cells j.pl w.conds w.room j.ctx.sigVersion).length := by
        simp [cells, openWords]
        omega
      exact ⟨h.holds.cell_apart (i := 3) (k := 5) (at_ _ (by decide)) (at_ _ (by decide))
        (by decide), h.holds.cell_apart (i := 3) (k := 6) (at_ _ (by decide)) (at_ _ (by decide))
        (by decide)⟩
  constructor
  · intro r mem
    simp only [turnWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact field_apart fits 352 24 128 40 (by decide) (by decide)
    · exact field_apart fits 352 24 176 112 (by decide) (by decide)
    · exact field_apart fits 352 24 168 8 (by decide) (by decide)
    · exact field_apart fits 352 24 296 8 (by decide) (by decide)
    · exact field_apart fits 352 24 328 8 (by decide) (by decide)
    · exact field_apart fits 352 24 376 8 (by decide) (by decide)
    · exact stack.1
    · exact stack.2
  · intro r mem
    simp only [turnWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact field_apart fits 384 48 128 40 (by decide) (by decide)
    · exact field_apart fits 384 48 176 112 (by decide) (by decide)
    · exact field_apart fits 384 48 168 8 (by decide) (by decide)
    · exact field_apart fits 384 48 296 8 (by decide) (by decide)
    · exact field_apart fits 384 48 328 8 (by decide) (by decide)
    · exact field_apart fits 384 48 376 8 (by decide) (by decide)
    · exact fields (by simp [cells])
    · exact fields (by simp [cells])

/-- The changes between two scripts keep the slice of the conditionals and the
fields for the witness program. -/
theorem Primed.turn_kept (h : Primed j w m)
    (spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap) :
    (∀ x, Hits (j.pl.vm + 352, 24) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x :=
  ⟨h.kept_apart spent (.inr (by simp [cells, openWords])) h.turn_apart.1,
    h.fields_kept spent h.turn_apart.2⟩

/-- The changes of the default case also keep the main stack and the list of
scripts. -/
theorem Primed.advance_kept (h : Primed j w m)
    (spent : GoSpent j.H w.a.sp (advanceWords j.pl) cost m heap) :
    (∃ items, w.st.stack = items.map Item.bytes ∧
      Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items) ∧
      ∀ x, Hits (j.pl.vm + 128, 24) x → heap x = m x := by
  have fits := h.holds.engine.read.1
  have at_ (i : Nat) (lt : i < 8) : i < (cells j.pl w.conds w.room j.ctx.sigVersion).length := by
    simp [cells, openWords]
    omega
  have cell (i k : Nat) (lt : i < 8) (lt' : k < 8) (ne : i ≠ k) :=
    h.holds.cell_apart (at_ i lt) (at_ k lt') ne
  have still {r : Word × Nat} (mem : r ∈ stillWords j.pl.vm) (i : Nat) (lt : i < 8) :=
    (h.holds.clear r mem _ (List.getElem_mem (at_ i lt))).symm
  constructor
  · obtain ⟨items, eq, old⟩ := h.holds.stack
    have rows : ∀ x, Hits (j.pl.main, 24 * j.pl.rows) x → heap x = m x := by
      refine h.kept_apart spent (.inr (by simp [cells])) fun r mem => ?_
      simp only [advanceWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · refine (still (r := (j.pl.vm + 128, 40)) (.head _) 5 (by decide)).mono_right ?_
        have := Part.at_ (s := (j.pl.vm + 128, 40)) 24 16 (show 24 + 16 ≤ 40 by decide)
        rwa [BitVec.add_assoc] at this
      · exact still (r := (j.pl.vm + 176, 112)) (.tail _ (.head _)) 5 (by decide)
      · exact cell 5 0 (by decide) (by decide) (by decide)
      · exact cell 5 2 (by decide) (by decide) (by decide)
      · exact cell 5 4 (by decide) (by decide) (by decide)
      · exact cell 5 6 (by decide) (by decide) (by decide)
    have count : ∀ x, Hits (j.pl.vm + 296, 8) x → heap x = m x := by
      refine h.kept_apart spent (.inr (by simp [cells, openWords])) fun r mem => ?_
      simp only [advanceWords, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact field_apart fits 296 8 152 16 (by decide) (by decide)
      · exact field_apart fits 296 8 176 112 (by decide) (by decide)
      · exact field_apart fits 296 8 168 8 (by decide) (by decide)
      · exact field_apart fits 296 8 328 8 (by decide) (by decide)
      · exact field_apart fits 296 8 376 8 (by decide) (by decide)
      · exact cell 1 6 (by decide) (by decide) (by decide)
    exact ⟨items, eq, stacked_kept old (fun x mem => ⟨mem, (h.stretch
      (turn_spent (advance_turn spent))).1 x mem⟩)
      (read_first count (h.holds.engine.read.field 296 8 (by decide)).1 le_rfl) rows
      (h.holds.cell_fits (at_ 5 (by decide)))⟩
  · intro x hit
    have wide : Hits (j.pl.vm + 128, 40) x :=
      Nat.lt_of_lt_of_le hit (show 24 ≤ 40 by decide)
    obtain ⟨o, lt, rfl⟩ := wide.offset
    refine spent.kept _ ((h.holds.still (j.pl.vm + 128, 40) (.head _)).safe.2 o lt) fun r mem => ?_
    by_contra! inside
    refine absurd inside ?_
    simp only [advanceWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact field_apart fits 128 24 152 16 (by decide) (by decide) _ hit
    · exact field_apart fits 128 24 176 112 (by decide) (by decide) _ hit
    · exact field_apart fits 128 24 168 8 (by decide) (by decide) _ hit
    · exact field_apart fits 128 24 328 8 (by decide) (by decide) _ hit
    · exact field_apart fits 128 24 376 8 (by decide) (by decide) _ hit
    · exact h.holds.clear (j.pl.vm + 128, 40) (.head _) _ (by simp [cells]) _ wide

/-- After stores to the words of the default case the loop is ready for the
script with the number `i`. The set `J` has bytes of new objects that become
inputs. -/
theorem Ready.advance_new {i cap spare : Nat} {text : Word} {script : List UInt8}
    {J : Word → Prop} (h : Ready j w m)
    (spent : GoSpent j.H w.a.sp (advanceWords j.pl) cost m heap)
    (fresh : ∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x)
    (closed : w.st.conditions = []) (base : j.ctx.sigVersion = .base)
    (entry : ScriptAt j.p w.I m j.pl.table i text cap script)
    (index : readLE heap (j.pl.vm + 152) 8 = word i ∧ i < j.pl.count)
    (zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0 ∧
      readLE heap (j.pl.vm + 168) 8 = 0)
    (token : TokenAt j.pl.vm text script.length cap 0 heap ∧
      readLE heap (j.pl.vm + 208) 4 = 0xffffffff)
    (parsed : Spend.Parses script)
    (mode : j.pl.tap = 0 ∧ (readLE m (j.pl.vm + 392) 8 = 0 ∨
      ∀ t ∈ Token.readAll script, Bare t.opcode))
    (enough : script.length * j.fee + spare ≤ j.H.room heap) :
    Ready (j.goto i text cap script) (w.start J w.st.stack 0 spare) heap := by
  have turn := advance_turn spent
  have wide := turn_spent (w := w) turn
  obtain ⟨record, fields⟩ := h.turn_kept turn
  obtain ⟨stack, scripts⟩ := h.advance_kept spent
  have same := (h.stretch wide).1
  have e := h.holds.engine
  have grow : ∀ x, w.I x → (w.I x ∨ J x) ∧ heap x = m x := fun x mem => ⟨.inl mem, same x mem⟩
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  have version : ({ j.ctx with script := script } : Context).sigVersion = .base := base
  have small : w.st.stack.length + 0 ≤ 1000 := by
    have := h.small
    omega
  refine ⟨h.next wide fresh ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_ ?_, small⟩
  · rw [version]
    nofun
  · rw [version]
    exact .nil
  · have old := h.holds.record
    rw [closed] at old
    exact ⟨(part (off := 352) (n := 24) 0 8 record (by decide) (by decide)).trans old.1,
      (part (off := 352) (n := 24) 8 8 record (by decide) (by decide)).trans old.2.1,
      (part (off := 352) (n := 24) 16 8 record (by decide) (by decide)).trans old.2.2⟩
  have program := part (off := 384) (n := 48) 8 8 fields (by decide) (by decide)
  exact {
    engine := e.next grow ⟨rfl, rfl, rfl, rfl⟩ rfl
      ⟨(part (off := 128) (n := 24) 0 8 scripts (by decide) (by decide)).trans e.scripts.1,
        (part (off := 128) (n := 24) 8 8 scripts (by decide) (by decide)).trans e.scripts.2⟩
      index (entry.kept grow)
      ((part (off := 384) (n := 48) 40 8 fields (by decide) (by decide)).trans e.tap)
    stack := by
      obtain ⟨items, eq, held⟩ := stack
      exact ⟨items, eq, held.1, held.2.1, held.2.2.1, fun x mem =>
        ⟨(held.2.2.2 x mem).1.mono fun _ s => ⟨s.1, .inl s.2⟩, (held.2.2.2 x mem).2⟩⟩
    altStack := zeros.1
    count := zeros.2.1
    separator := zeros.2.2
    token := token.1
    position := token.2
    parsed := parsed
    mode := fun t mem => by
      change Mode heap _ _ j.ctx.sigVersion
      rw [base]
      exact ⟨mode.1, mode.2.imp (fun none => program.trans none) fun all => all t mem⟩
    tap := by
      change TapHolds _ _ _ _ _ j.ctx.sigVersion
      rw [base]
      trivial
    enough := by
      rw [Job.hoard_other (by change j.ctx.sigVersion ≠ _; rw [base]; decide)]
      exact enough }

/-- After the stores of the default case the loop is ready for the script with
the number `i`. -/
theorem Ready.advance {i cap spare : Nat} {text : Word} {script : List UInt8}
    (h : Ready j w m) (spent : GoSpent j.H w.a.sp (advanceWords j.pl) cost m heap)
    (closed : w.st.conditions = []) (base : j.ctx.sigVersion = .base)
    (entry : ScriptAt j.p w.I m j.pl.table i text cap script)
    (index : readLE heap (j.pl.vm + 152) 8 = word i ∧ i < j.pl.count)
    (zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0 ∧
      readLE heap (j.pl.vm + 168) 8 = 0)
    (token : TokenAt j.pl.vm text script.length cap 0 heap ∧
      readLE heap (j.pl.vm + 208) 4 = 0xffffffff)
    (parsed : Spend.Parses script)
    (mode : j.pl.tap = 0 ∧ (readLE m (j.pl.vm + 392) 8 = 0 ∨
      ∀ t ∈ Token.readAll script, Bare t.opcode))
    (enough : script.length * j.fee + spare ≤ j.H.room heap) :
    Ready (j.goto i text cap script) (w.start (fun _ => False) w.st.stack 0 spare) heap :=
  h.advance_new spent nofun closed base entry index zeros token parsed mode enough

end BtcLean.Impl.ISA.Loop
