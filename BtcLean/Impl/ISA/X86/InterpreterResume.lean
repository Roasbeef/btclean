import BtcLean.Impl.ISA.X86.InterpreterExecData
import BtcLean.Impl.ISA.X86.InterpreterRestart
import BtcLean.Impl.ISA.X86.InterpreterSpend

/-!
  # The main stack changes and the rest stays on x86-64

  Most steps change only the payload and the main stack. If the changes are
  counted from the start of such a step, the bound on them does not contain
  the alternative stack. So it is still in place after the step.

  Checked claims:
  * `Between.altApart`: the alternative stack is apart from everything that
    such a step may change.
  * `Between.resumeWith`: the whole state is in place after a step that also
    changes the execution data of a tapscript.
  * `Between.resume`: the same for a step that leaves this data alone.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState CheckContext SigVersion)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out z : Word} {E : EvalCall} {table tx cache : Word}
  {ctx : CheckContext} {mine blocks : List (Word × Nat)} {weight : Int}
  {k j n room cap : Nat} {last : List UInt8} {rows : List StackRow} {s : ExecState} {L : Layout}
  {stack : List (List UInt8)}

/-- The facts about the call do not depend on its local variables. -/
theorem EvalFixed.during (h : EvalFixed p H lib S base start fs E) :
    EvalFixed p H lib S base start fs (E.during s L) :=
  have ⟨c, small⟩ := h
  ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8, c.9, c.10, c.11, c.12, c.13, c.14, c.15, c.16, c.17,
    c.18, c.19, c.20⟩, small⟩

/-- The facts about the checker do not depend on them either. -/
theorem EvalSpend.owning {flags : Script.Flags} {version : SigVersion}
    (h : EvalSpend p H lib S base E table tx cache ctx flags version) :
    EvalSpend p H lib S base ((E.during s L).owning blocks) table tx cache ctx flags version :=
  ⟨h.spend, h.entry, h.entryRead, h.entryOwn, h.entryAway, h.timelocks, h.flagsArg,
    h.ecdsa, h.versionArg⟩

/-- Nor on the position of the reader. -/
theorem EvalSpend.at_ {flags : Script.Flags} {version : SigVersion}
    (h : EvalSpend p H lib S base E table tx cache ctx flags version) (z : Word) :
    EvalSpend p H lib S base (E.at_ z) table tx cache ctx flags version :=
  ⟨h.spend, h.entry, h.entryRead, h.entryOwn, h.entryAway, h.timelocks, h.flagsArg,
    h.ecdsa, h.versionArg⟩

/-- The blocks of the alternative stack are apart from everything that an
opcode on the main stack may change. -/
theorem Between.altApart (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k m s L) (own : ∀ b ∈ blocks, b ∈ L.blocks ∨ Part b S) :
    ∀ r ∈ ((E.during s L).owning blocks).ranges, ∀ b ∈ L.altBlocks, Apart r b := by
  have listed (b : Word × Nat) (mem : b ∈ L.altBlocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  have gap (b : Word × Nat) (mem : b ∈ L.altBlocks) {r : Word × Nat} (part : Part r S) :
      Apart r b := ((h.stage.work.away b (listed b mem)).mono_right part).symm
  intro r mem b mem'
  change r ∈ E.range :: (E.vec, 24) :: (E.err, 4) :: blocks at mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | mem
  · exact gap b mem' fixed.frame.inside
  · exact gap b mem' fixed.inside
  · exact gap b mem' fixed.errInside
  · rcases own r mem with mem | part
    · exact (List.pairwise_append.mp h.stage.work.apart).2.2 r mem b (List.mem_append_left _ mem')
    · exact gap b mem' part

/-- After changes to the main stack and to the execution data the whole state
is again in place. The script reader may have moved to `z`. -/
theorem Between.resumeWith (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine (k + j) m s L) (items : stackItems rows = stack)
    (own : ∀ b ∈ blocks, b ∈ L.blocks ∨ b = (E.exec, E.execSize))
    (later : Stage H S base m (((E.at_ z).during s L).owning blocks) (L.altBlocks ++ mine) k heap
      n old room last out cap rows [])
    (held : E.version = 3#64 →
      ExecHeld start heap E.exec E.single { s with validationWeight := weight }) :
    Between H S base start (E.at_ z) mine k heap
      { s with stack := stack, opCount := n, validationWeight := weight }
      (L.main old room last out cap rows) := by
  obtain ⟨news, trail, listed⟩ := h.trail
  obtain ⟨more, changes, listed'⟩ := later.trail
  have ownL : ∀ b ∈ blocks, b ∈ E.ranges ∨ b ∈ news := fun b mem => (own b mem).symm.imp
    (fun eq => by simp [eq, EvalCall.ranges, exec.listed])
    fun mem => listed b (List.mem_append_left _ mem)
  have joined : HeapTrail H E.ranges start heap (more ++ news) :=
    EvalCall.resume (E := E.during s L) trail ownL changes
  have gap := h.altApart (blocks := blocks) fixed fun b mem =>
    (own b mem).imp_right fun eq => by rw [eq]; exact exec.inside
  have cell (o : Word) (i : Nat) (w : Word)
      (mem : (o, i, w) ∈ (((E.at_ z).during s L).owning blocks).cells) :
      readLE heap (E.sp + o) i = w := later.cells _ mem
  have alt : StackVector heap (E.sp + 320#64) L.altOut L.altCap L.altRows := by
    refine ⟨cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning,
      EvalCall.at_]), ?_,
      ?_, h.alt.fits, h.alt.small, h.alt.null,
      h.alt.kept changes.keeps (fun b mem => Heap.block_owned (h.stage.work.live b
        (List.mem_append_right _ (List.mem_append_left _ mem))))
        (fun r mem => h.alt.apartFront (gap r mem))
        fun r mem b mem' => gap r mem b (List.mem_append_right _ mem')⟩
    · rw [BitVec.add_assoc]
      exact cell 328#64 8 _ (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning,
      EvalCall.at_])
    · rw [BitVec.add_assoc]
      exact cell 336#64 8 _ (by simp [EvalCall.cells, EvalCall.during, EvalCall.owning,
      EvalCall.at_])
  exact ⟨Stage.resume trail ownL later, alt, h.altShort, ⟨more ++ news, joined, fun b mem =>
    (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (listed' b mem))
      fun mem => List.mem_append_right _ (listed b (List.mem_append_right _ mem))⟩, items,
    h.altItems, h.within, fun tap => (held tap).move (fun _ _ => rfl) rfl rfl⟩

/-- After changes to the main stack alone the whole state is again in place. -/
theorem Between.resume (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine (k + j) m s L) (items : stackItems rows = stack)
    (later : Stage H S base m (((E.at_ z).during s L).owning L.blocks) (L.altBlocks ++ mine) k heap
      n old room last out cap rows []) :
    Between H S base start (E.at_ z) mine k heap { s with stack := stack, opCount := n }
      (L.main old room last out cap rows) := by
  obtain ⟨more, changes, -⟩ := later.trail
  refine h.resumeWith (weight := s.validationWeight) fixed exec items (fun _ => .inl) later
    (exec.held h.stage.work changes.keeps (fun r mem => ?_) h.held)
  change r ∈ E.range :: (E.vec, 24) :: (E.err, 4) :: L.blocks at mem
  simp only [List.mem_cons] at mem
  exact mem.imp_right (.imp_right (.imp_right (List.mem_append_left _)))

end BtcLean.Impl.ISA.X86.Interpreter
