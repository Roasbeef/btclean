import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalRows

/-!
  # The top of the script stack and the end of a handler on RV64

  Every handler but the pushes first reads the header of the top element.
  It ends at the code that counts the elements for the size check.

  Checked claims:
  * `Stage.top`: the header and the contents of the top element.
  * `Checking.going`: the count of the elements reaches the size check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out vec sp altHi altLo : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap count : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow} {post : State → Prop} {stack : List (List UInt8)}
  {r : Nat → Word} {f : Flags}

/-- What a handler needs to know about the top element. -/
theorem Stage.top (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) temp) :
    row.At m (nextPlace out rows) ∧
      readLE m (E.vec + 8#64) 8 = nextPlace out rows + 24#64 ∧ rows.length ≤ 8000511 ∧
      Span p.readable (nextPlace out rows) 24 ∧
      Apart E.range (nextPlace out rows, 24) ∧ row.bytes.length ≤ 520 := by
  have fits := h.stack.fits
  have small := h.stack.small
  rw [List.length_append, List.length_singleton] at fits
  have header := h.stack.rows rows.length (by simp)
  simp only [List.getElem_concat_length] at header
  obtain ⟨b, mem, part⟩ := h.stack.header (i := rows.length) (by omega)
  have own : b ∈ stageBlocks old room out cap (rows ++ [row]) temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ mem)))
  refine ⟨header, ?_, by omega, fixed.ses.readable h.work (r := (nextPlace out rows, 24))
    ⟨b, List.mem_cons_of_mem _ own, part⟩,
    (((h.work.away b own).mono part).mono_right fixed.frame.inside).symm,
    h.short row (by simp)⟩
  rw [h.stack.last, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
  exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm

/-- The place behind the headers is aligned. -/
theorem place_even (even : out.toNat % 8 = 0) (rows : List StackRow) :
    (nextPlace out rows).toNat % 8 = 0 := by
  rw [nextPlace, word]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The header of the stack is apart from the top header. -/
theorem Stage.topVec (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) temp) :
    Apart (E.vec, 24) (nextPlace out rows, 24) := by
  have fits := h.stack.fits
  rw [List.length_append, List.length_singleton] at fits
  obtain ⟨b, mem, part⟩ := h.stack.header (i := rows.length) (by omega)
  have own : b ∈ stageBlocks old room out cap (rows ++ [row]) temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ mem)))
  exact (((h.work.away b own).mono part).mono_right fixed.inside).symm

/-- The contents of the top element can be read. -/
theorem Stage.topBytes (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) temp)
    (some : row.bytes ≠ []) :
    Span p.readable row.ptr row.bytes.length ∧ Apart S (row.ptr, row.bytes.length) := by
  obtain ⟨header, -, -, -, -, short⟩ := h.top fixed
  obtain ⟨b, mem, part⟩ := header.inside some
  have own : b ∈ stageBlocks old room out cap (rows ++ [row]) temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (row_block (by simp) mem)))
  exact ⟨fixed.ses.readable h.work (r := (row.ptr, row.bytes.length))
    ⟨b, List.mem_cons_of_mem _ own, part⟩,
    ((h.work.away b own).mono part).symm⟩

/-- An empty top element also has a valid address. -/
theorem Stage.topSpan (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) temp) :
    Span p.readable row.ptr row.bytes.length ∧ Apart S (row.ptr, row.bytes.length) := by
  by_cases none : row.bytes = []
  · rw [none]
    exact ⟨⟨by simp; omega, fun i lt => absurd lt (Nat.not_lt_zero i)⟩,
      fun x _ hit => absurd hit (Nat.not_lt_zero _)⟩
  · exact h.topBytes fixed none

/-- The continuation after a handler. -/
def Going (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ v old room last out cap rows, EvalSite E (evalEntry + 460) v → stackItems rows = stack →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- What the size check needs. X25 and X26 hold both ends of the headers of
the alternative stack, X20 the constant for the length of a vector and X12
the number of elements on the main stack. -/
def Checking (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ v old room last out cap rows, EvalSite E (evalEntry + 484) v →
    v.regs 25 = E.altLast → v.regs 26 = E.altFirst → v.regs 20 = third →
    v.regs 12 = word rows.length → stackItems rows = stack →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- A finished handler reaches the size check. -/
theorem Checking.going (fixed : EvalFixed p H lib S base start cell E)
    (next : Checking p H lib post S base start E mine k n stack) :
    Going p H lib post S base start E mine k n stack := by
  intro v old room last out cap rows site items h
  have linked := fixed.linked.work fixed.ses h.work
  have at_ (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE v.mem (E.sp + o) i = w := h.cells _ mem
  have alt := at_ 336#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := at_ 344#64 8 E.altLast (by simp [EvalCall.cells])
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have regs := site.hold.all
  have ratio := fixed.third.now h.work
  obtain ⟨pc, r, m⟩ := v
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pcT, kept, r25, r26, r12, r20, same⟩ :=
    countStack linked (fixed.frame.room fixed.ses) regs.1 regs.2.2.2.1 readVec fixed.vecEven
      h.stack.first h.stack.last (le_trans h.stack.fits h.stack.small) alt altEnd ratio
      fixed.third.read
  exact .code path (next t old room last out cap rows ⟨pcT, hold.keep kept⟩ r25 r26 r20 r12 items
    (by rwa [same]))

end BtcLean.Impl.ISA.RV64.CoreEval
