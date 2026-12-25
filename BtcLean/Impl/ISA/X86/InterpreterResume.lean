import BtcLean.Impl.ISA.X86.InterpreterBetween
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
  * `Between.resume`: the whole state is in place after the step.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState SpendContext SigVersion)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out z : Word} {E : EvalCall} {table tx cache : Word}
  {ctx : SpendContext} {mine : List (Word × Nat)} {k j n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {s : ExecState} {L : Layout} {stack : List (List UInt8)}

/-- The facts about the call do not depend on its local variables. -/
theorem EvalFixed.during (h : EvalFixed p H lib S base start fs E) :
    EvalFixed p H lib S base start fs (E.during s L) :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16, h.17,
    h.18, h.19, h.20⟩

/-- The facts about the checker do not depend on them either. -/
theorem EvalSpend.owning {flags : Script.Flags} {version : SigVersion}
    {blocks : List (Word × Nat)}
    (h : EvalSpend p H S base E table tx cache ctx flags version) :
    EvalSpend p H S base ((E.during s L).owning blocks) table tx cache ctx flags version :=
  ⟨h.spend, h.entry, h.entryRead, h.entryOwn, h.entryAway, h.timelocks, h.flagsArg,
    h.ecdsa, h.versionArg⟩

/-- Nor on the position of the reader. -/
theorem EvalSpend.at_ {flags : Script.Flags} {version : SigVersion}
    (h : EvalSpend p H S base E table tx cache ctx flags version) (z : Word) :
    EvalSpend p H S base (E.at_ z) table tx cache ctx flags version :=
  ⟨h.spend, h.entry, h.entryRead, h.entryOwn, h.entryAway, h.timelocks, h.flagsArg,
    h.ecdsa, h.versionArg⟩

/-- The version is one of the two for ECDSA. -/
theorem EvalSpend.versions {flags : Script.Flags} {version : SigVersion}
    (h : EvalSpend p H S base E table tx cache ctx flags version) :
    E.version = 0 ∨ E.version = 1 := by
  rw [h.versionArg, versionWord]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The blocks of the alternative stack are apart from everything that an
opcode on the main stack may change. -/
theorem Between.altApart (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine k m s L) :
    ∀ r ∈ ((E.during s L).owning L.blocks).ranges, ∀ b ∈ L.altBlocks, Apart r b := by
  have own (b : Word × Nat) (mem : b ∈ L.altBlocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  have gap (b : Word × Nat) (mem : b ∈ L.altBlocks) {r : Word × Nat} (part : Part r S) :
      Apart r b := ((h.stage.work.away b (own b mem)).mono_right part).symm
  intro r mem b mem'
  change r ∈ E.range :: (E.vec, 24) :: (E.err, 4) :: L.blocks at mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | mem
  · exact gap b mem' fixed.frame.inside
  · exact gap b mem' fixed.inside
  · exact gap b mem' fixed.errInside
  · exact (List.pairwise_append.mp h.stage.work.apart).2.2 r mem b (List.mem_append_left _ mem')

/-- After changes to the main stack the whole state is again in place. The
script reader may have moved to `z`. -/
theorem Between.resume (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine (k + j) m s L) (items : stackItems rows = stack)
    (later : Stage H S base m (((E.at_ z).during s L).owning L.blocks) (L.altBlocks ++ mine) k heap
      n old room last out cap rows []) :
    Between H S base start (E.at_ z) mine k heap { s with stack := stack, opCount := n }
      (L.main old room last out cap rows) := by
  obtain ⟨news, trail, own⟩ := h.trail
  obtain ⟨more, changes, listed⟩ := later.trail
  have ownL : ∀ b ∈ L.blocks, b ∈ news := fun b mem => own b (List.mem_append_left _ mem)
  have joined : HeapTrail H E.ranges start heap (more ++ news) :=
    EvalCall.resume (E := E.during s L) trail ownL changes
  have gap := h.altApart fixed
  have cell (o : Word) (i : Nat) (w : Word)
      (mem : (o, i, w) ∈ (((E.at_ z).during s L).owning L.blocks).cells) :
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
    (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _ (listed b mem))
      fun mem => List.mem_append_right _ (own b (List.mem_append_right _ mem))⟩, items, h.altItems,
    h.within⟩

end BtcLean.Impl.ISA.X86.Interpreter
