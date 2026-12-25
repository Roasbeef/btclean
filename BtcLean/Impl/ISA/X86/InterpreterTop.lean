import BtcLean.Impl.ISA.X86.InterpreterPushGrow
import BtcLean.Impl.ISA.X86.InterpreterTemp

/-!
  # The top of the script stack and the end of a handler on x86-64

  Every handler but the pushes first reads the header of the top element.
  It ends at the code that counts the elements for the size check.

  Checked claims:
  * `Stage.top`: the header and the contents of the top element.
  * `Checking.going`: the count of the elements reaches the size check.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out vec sp altHi altLo : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap count : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow} {post : State → Prop} {stack : List (List UInt8)}
  {r : Nat → Word} {f : Flags}

/-- What a handler needs to know about the top element. -/
theorem Stage.top (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) temp) :
    row.At m (nextPlace out rows) ∧
      readLE m (E.vec + 8#64) 8 = nextPlace out rows + 24#64 ∧ rows.length ≤ 2047 ∧
      UserSpan p.readable (nextPlace out rows) 24 ∧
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
    ⟨b, List.mem_cons_of_mem _ own, part⟩ (by decide : 24 < 2 ^ 47),
    (((h.work.away b own).mono part).mono_right fixed.frame.inside).symm,
    h.short row (by simp)⟩
  rw [h.stack.last, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
  exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm

/-- The header of the stack is apart from the top header. -/
theorem Stage.topVec (fixed : EvalFixed p H lib S base start fs E)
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
theorem Stage.topBytes (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) temp)
    (some : row.bytes ≠ []) :
    UserSpan p.readable row.ptr row.bytes.length ∧ Apart S (row.ptr, row.bytes.length) := by
  obtain ⟨header, -, -, -, -, short⟩ := h.top fixed
  obtain ⟨b, mem, part⟩ := header.inside some
  have own : b ∈ stageBlocks old room out cap (rows ++ [row]) temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (row_block (by simp) mem)))
  exact ⟨fixed.ses.readable h.work (r := (row.ptr, row.bytes.length))
    ⟨b, List.mem_cons_of_mem _ own, part⟩ (by dsimp only; omega),
    ((h.work.away b own).mono part).symm⟩

/-- An empty top element also has a valid address. -/
theorem Stage.topSpan (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (rows ++ [row]) temp) :
    UserSpan p.readable row.ptr row.bytes.length ∧ Apart S (row.ptr, row.bytes.length) := by
  by_cases none : row.bytes = []
  · rw [none]
    exact ⟨⟨by simp; omega, fun i lt => absurd lt (Nat.not_lt_zero i)⟩,
      fun x _ hit => absurd hit (Nat.not_lt_zero _)⟩
  · exact h.topBytes fixed none

/-- The continuation after a handler. -/
def Going (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ v old room last out cap rows, EvalSite fs E (evalEntry + 638) v → stackItems rows = stack →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- The number of elements is computed from both ends. -/
private theorem counted (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 2048)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 638, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 638 = Piece.loop.base + 148 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  x86_steps 1 linked ex room [top, frame, vecAt, first, last, alt, altEnd] 194
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
    rfl, ?_, rfl⟩
  have := RV64.Eval.count out (n := count) (by omega)
  refine Eq.trans ?_ this
  change (out + (word (24 * count) + -out)).sshiftRight 3 * _ = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- A finished handler reaches the size check. -/
theorem Checking.going (fixed : EvalFixed p H lib S base start fs E)
    (next : Checking p H lib post S base start fs E mine k n stack) :
    Going p H lib post S base start fs E mine k n stack := by
  intro v old room last out cap rows site items h
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE v.mem (E.sp + o) i = w := h.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells])
  have alt := cell 320#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cell 328#64 8 E.altLast (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, r, f, m, fsV⟩ := v
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, r13, r15, r2, same⟩ :=
    counted (f := f) (fs := fsV) linked room' top frame vecAt readVec h.stack.first h.stack.last
      (le_trans h.stack.fits h.stack.small) alt altEnd
  exact .code path (next t old room last out cap rows ⟨pcT, topT, frameT, scriptT.trans script,
    tlsT, path.direction.trans df⟩ r13 r15 r2 items (by rwa [same]))

end BtcLean.Impl.ISA.X86.Interpreter
