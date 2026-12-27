import BtcLean.Impl.ISA.RangeOffsets
import BtcLean.Impl.ISA.X86.LoopCaller

/-!
  # The objects of a new engine for btcd's script loop on x86-64

  NewEngine allocates the engine, the list of the two scripts and the arrays of
  the two stacks. Some words of the engine never change after that. The loop
  treats these words and the list of scripts as inputs.

  Checked claims:
  * If the four objects are apart, the loop owns all words that it changes, and
    these words do not overlap.
  * The loop has its frame, with the new inputs.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The inputs of the loop: the inputs `I` of Execute, the list of scripts and
the words of the engine that never change. -/
def taken (vm pair : Word) (I : Word → Prop) (x : Word) : Prop :=
  I x ∨ Hits (pair, 48) x ∨ ∃ r ∈ fixedWords vm, Hits r x

/-- The heap and the stack after the return of NewEngine. The set `I` holds the
inputs of Execute that are older than the engine. -/
structure Arrival (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm pair main alt : Word) (m : Memory) : Prop where
  /-- The stack area, the goroutine and the inputs. -/
  frame : GoFrame p H a g I m m
  /-- The engine. -/
  engine : GoOwned p H a I vm 440 m
  /-- The list of the two scripts. -/
  list : GoOwned p H a I pair 48 m
  /-- The array of the main stack. -/
  items : GoOwned p H a I main (24 * 1003) m
  /-- The array of the altstack. -/
  others : GoOwned p H a I alt (24 * 1000) m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g vm pair main alt o x : Word}
  {I : Word → Prop} {m : Memory} {n k : Nat}

/-- The four objects do not overlap. -/
def Separate (vm pair main alt : Word) : Prop :=
  [(vm, 440), (pair, 48), (main, 24 * 1003), (alt, 24 * 1000)].Pairwise Apart

private theorem inside (o : Word) (n : Nat) (fits : o.toNat + n ≤ 440) :
    Part (vm + o, n) (vm, 440) := by
  have := Part.at_ (s := (vm, 440)) o n fits
  exact this

/-- The fixed words lie in the engine. -/
theorem fixed_part {r : Word × Nat} (mem : r ∈ fixedWords vm) : Part r (vm, 440) := by
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Part.head (a := vm) (by decide : 128 ≤ 440)
  · exact inside 288 8 (by decide)
  · exact inside 304 24 (by decide)
  · exact inside 336 16 (by decide)
  · exact inside 432 8 (by decide)
  · exact inside 416 8 (by decide)

/-- The fixed words as offsets in the engine. -/
private def fixedSlots : List (Word × Nat) :=
  [(0, 128), (288, 8), (304, 24), (336, 16), (432, 8), (416, 8)]

private theorem fixed_slot {r : Word × Nat} (mem : r ∈ fixedWords vm) :
    ∃ q ∈ fixedSlots, r = (vm + q.1, q.2) := by
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, 128), .head _, by rw [show vm + (0 : Word) = vm from BitVec.add_zero vm]⟩
  · exact ⟨(288, 8), by simp [fixedSlots], rfl⟩
  · exact ⟨(304, 24), by simp [fixedSlots], rfl⟩
  · exact ⟨(336, 16), by simp [fixedSlots], rfl⟩
  · exact ⟨(432, 8), by simp [fixedSlots], rfl⟩
  · exact ⟨(416, 8), by simp [fixedSlots], rfl⟩

private theorem gap (h : GoOwned p H a I o n m) (mem : I x) : ¬Hits (o, n) x :=
  Nat.not_lt.mpr (h.apart x mem)

namespace Arrival

/-- An object apart from the engine and the list of scripts holds no input of
the loop. -/
private theorem widen (one : Apart (o, n) (vm, 440)) (two : Apart (o, n) (pair, 48))
    (h : GoOwned p H a I o n m) : GoOwned p H a (taken vm pair I) o n m := by
  refine { h with apart := fun x mem => Nat.not_lt.mp ?_ }
  rcases mem with old | list | ⟨r, mem, hit⟩
  · exact gap h old
  · exact fun mine => two x mine list
  · exact fun mine => one x mine (fixed_part mem x hit)

/-- The words of the engine that the loop changes. -/
private theorem word_owned (h : Arrival p H a g I vm pair main alt m)
    (apart : Separate vm pair main alt) (o : Word) (n : Nat)
    (fits : o.toNat + n ≤ 440)
    (free : ∀ r ∈ fixedSlots, SlotsApart (o, n) r) :
    GoOwned p H a (taken vm pair I) (vm + o) n m := by
  have inner : Part (vm + o, n) (vm, 440) := inside o n fits
  have at_ : vm + o = vm + BitVec.ofNat 64 o.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have pairwise := apart
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at pairwise
  exact {
    read := at_ ▸ h.engine.read.field o.toNat n fits
    write := at_ ▸ h.engine.write.field o.toNat n fits
    safe := at_ ▸ h.engine.safe.field o.toNat n fits
    off := at_ ▸ h.engine.off.field o.toNat n fits
    apart := fun x mem => Nat.not_lt.mp fun mine => by
      rcases mem with old | list | ⟨r, mem, hit⟩
      · exact gap h.engine old (inner x mine)
      · exact pairwise.1.1 x (inner x mine) list
      obtain ⟨q, one, rfl⟩ := fixed_slot mem
      exact (free q one).spots x mine hit }

/-- The loop owns the words that an opcode may change. -/
theorem cells (h : Arrival p H a g I vm pair main alt m)
    (apart : Separate vm pair main alt) {pl : Place} (engine : pl.vm = vm) (one : pl.main = main)
    (two : pl.alt = alt) (rows : pl.rows = 1003) :
    ∀ r ∈ cells pl 0 0 .base, GoOwned p H a (taken vm pair I) r.1 r.2 m := by
  have pairwise := apart
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    or_false, forall_eq] at pairwise
  obtain ⟨⟨vp, vmain, valt⟩, ⟨pmain, palt⟩, malt, -⟩ := pairwise
  intro r mem
  simp only [Loop.cells, openWords, tapWords, engine, one, two, rows, List.cons_append,
    List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.word_owned apart 168 8 (by decide) (by decide)
  · exact h.word_owned apart 296 8 (by decide) (by decide)
  · exact h.word_owned apart 328 8 (by decide) (by decide)
  · exact h.word_owned apart 352 24 (by decide) (by decide)
  · exact h.word_owned apart 376 8 (by decide) (by decide)
  · exact widen vmain.symm pmain.symm h.items
  · exact widen valt.symm palt.symm h.others
  · have none (P : Word → Prop) : Span P 0 0 :=
      ⟨by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩
    exact ⟨none _, none _, none _, none _, fun _ _ => Nat.zero_le _⟩

/-- The loop owns the words that change between two scripts. -/
theorem still (h : Arrival p H a g I vm pair main alt m) (apart : Separate vm pair main alt) :
    ∀ r ∈ stillWords vm, GoOwned p H a (taken vm pair I) r.1 r.2 m := by
  intro r mem
  simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact h.word_owned apart 128 40 (by decide) (by decide)
  · exact h.word_owned apart 176 112 (by decide) (by decide)
  · exact h.word_owned apart 384 32 (by decide) (by decide)
  · exact h.word_owned apart 424 8 (by decide) (by decide)

/-- The new objects are inputs of the loop from now on. -/
theorem taking (h : Arrival p H a g I vm pair main alt m) :
    GoFrame p H a g (taken vm pair I) m m := by
  have both (x : Word) (mem : Hits (pair, 48) x ∨ ∃ r ∈ fixedWords vm, Hits r x) :
      a.Off x ∧ H.Safe a.sp m x := by
    rcases mem with hit | ⟨r, mem, hit⟩
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      exact ⟨h.list.off.2 i lt, h.list.safe.2 i lt⟩
    obtain ⟨i, lt, rfl⟩ := (fixed_part mem x hit).offset
    exact ⟨h.engine.off.2 i lt, h.engine.safe.2 i lt⟩
  exact h.frame.protect (fun x mem => (both x mem).1) fun x mem => (both x mem).2

private theorem empty {r : Word × Nat} : Apart r (0, 8 * 0) :=
  fun _ _ hit => absurd hit (Nat.not_lt_zero _)

/-- The words of the engine that never change are inputs of the loop. -/
theorem fixed (h : Arrival p H a g I vm pair main alt m) :
    ∀ r ∈ fixedWords vm, Span (taken vm pair I) r.1 r.2 := by
  intro r mem
  have all : ∀ j < r.2, taken vm pair I (r.1 + BitVec.ofNat 64 j) :=
    fun j lt => .inr (.inr ⟨r, mem, hits_offset lt⟩)
  refine ⟨?_, all⟩
  have read := h.engine.read
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Nat.add_le_add_left (by decide : 128 ≤ 440) _).trans read.1
  · exact (read.field 288 8 (by decide)).1
  · exact (read.field 304 24 (by decide)).1
  · exact (read.field 336 16 (by decide)).1
  · exact (read.field 432 8 (by decide)).1
  · exact (read.field 416 8 (by decide)).1

/-- The words that an opcode may change do not overlap. -/
theorem cells_apart
    (apart : Separate vm pair main alt) {pl : Place} (engine : pl.vm = vm)
    (one : pl.main = main) (two : pl.alt = alt) (rows : pl.rows = 1003) :
    (Loop.cells pl 0 0 .base).Pairwise Apart := by
  have pairwise := apart
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    or_false, forall_eq] at pairwise
  obtain ⟨⟨-, vmain, valt⟩, -, malt, -⟩ := pairwise
  have slot {r q : Word × Nat} (away : SlotsApart r q) :
      Apart (vm + r.1, r.2) (vm + q.1, q.2) := away.spots
  simp only [Loop.cells, openWords, tapWords, engine, one, two, rows, List.cons_append,
    List.nil_append, List.append_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact slot (r := (168, 8)) (q := (296, 8)) (by decide)
  · exact slot (r := (168, 8)) (q := (328, 8)) (by decide)
  · exact slot (r := (168, 8)) (q := (352, 24)) (by decide)
  · exact slot (r := (168, 8)) (q := (376, 8)) (by decide)
  · exact vmain.mono (inside 168 8 (by decide))
  · exact valt.mono (inside 168 8 (by decide))
  · exact empty
  · exact slot (r := (296, 8)) (q := (328, 8)) (by decide)
  · exact slot (r := (296, 8)) (q := (352, 24)) (by decide)
  · exact slot (r := (296, 8)) (q := (376, 8)) (by decide)
  · exact vmain.mono (inside 296 8 (by decide))
  · exact valt.mono (inside 296 8 (by decide))
  · exact empty
  · exact slot (r := (328, 8)) (q := (352, 24)) (by decide)
  · exact slot (r := (328, 8)) (q := (376, 8)) (by decide)
  · exact vmain.mono (inside 328 8 (by decide))
  · exact valt.mono (inside 328 8 (by decide))
  · exact empty
  · exact slot (r := (352, 24)) (q := (376, 8)) (by decide)
  · exact vmain.mono (inside 352 24 (by decide))
  · exact valt.mono (inside 352 24 (by decide))
  · exact empty
  · exact vmain.mono (inside 376 8 (by decide))
  · exact valt.mono (inside 376 8 (by decide))
  · exact empty
  · exact malt
  · exact empty
  · exact empty

/-- The words that change between two scripts do not overlap them. -/
theorem still_clear
    (apart : Separate vm pair main alt) {pl : Place} (engine : pl.vm = vm)
    (one : pl.main = main) (two : pl.alt = alt) (rows : pl.rows = 1003) :
    ∀ r ∈ stillWords vm, ∀ q ∈ Loop.cells pl 0 0 .base, Apart r q := by
  have pairwise := apart
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    or_false, forall_eq] at pairwise
  obtain ⟨⟨-, vmain, valt⟩, -⟩ := pairwise
  have all (o : Word) (n : Nat) (fits : o.toNat + n ≤ 440)
      (free : ∀ q ∈ [((168 : Word), 8), (296, 8), (328, 8), (352, 24), (376, 8)],
        SlotsApart (o, n) q) : ∀ q ∈ Loop.cells pl 0 0 .base, Apart (vm + o, n) q := by
    intro q mem
    simp only [Loop.cells, openWords, tapWords, engine, one, two, rows, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (free (168, 8) (by simp)).spots
    · exact (free (296, 8) (by simp)).spots
    · exact (free (328, 8) (by simp)).spots
    · exact (free (352, 24) (by simp)).spots
    · exact (free (376, 8) (by simp)).spots
    · exact vmain.mono (inside o n fits)
    · exact valt.mono (inside o n fits)
    · exact empty
  intro r mem
  simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact all 128 40 (by decide) (by decide)
  · exact all 176 112 (by decide) (by decide)
  · exact all 384 32 (by decide) (by decide)
  · exact all 424 8 (by decide) (by decide)

end Arrival

end BtcLean.Impl.ISA.X86.Loop
