import BtcLean.Impl.ISA.X86.InterpreterTokenRead

/-!
  # A step seen from its own start

  The proof of a handler bounds all changes since some memory `start`. The
  loop can choose the memory at the start of the handler for it, and the
  blocks that the interpreter holds at that time for the ranges that the
  handler may change. Every other block then keeps its contents. This is how
  the alternative stack survives an opcode whose proof does not mention it.

  Checked claims:
  * `Stage.restart`: the facts about the call and the state hold from the
    current memory on.
  * `Stage.resume`: a state after the step is a state since the old start.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The same call with other blocks that may change. -/
def EvalCall.owning (E : EvalCall) (blocks : List (Word × Nat)) : EvalCall :=
  { E with blocks := blocks }

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old old' out out' : Word} {E : EvalCall}
  {mine mine' temp blocks news more : List (Word × Nat)} {k k' n n' room room' cap cap' : Nat}
  {last last' : List UInt8} {rows rows' : List StackRow}

/-- The blocks of the state are apart from the script object. -/
theorem Stage.objectApart (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    ∀ b ∈ stageBlocks old room out cap rows temp, Apart b (E.script, 32) := by
  obtain ⟨news, trail, own⟩ := h.trail
  intro b mem x hit both
  have taken := Heap.Owned.hit (r := (E.script, 32)) fixed.objectOwned both
  obtain ⟨r, mem', hits⟩ := trail.fresh b (own b mem) x hit taken
  exact fixed.objectClear r mem' x hits both

/-- The facts about the call hold from the current memory on. The step may
also change the blocks `more` of the caller. -/
theorem Stage.fixedWith (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows [])
    (own : ∀ b ∈ more, b ∈ E.blocks) :
    EvalFixed p H lib S base m fs (E.owning (more ++ stageBlocks old room out cap rows [])) := by
  obtain ⟨news, trail, -⟩ := h.trail
  obtain ⟨owned, bytes⟩ := h.scriptData fixed
  have ranges {q : Word × Nat} (outer : ∀ r ∈ E.ranges, Apart r q)
      (inner : ∀ b ∈ stageBlocks old room out cap rows [], Apart b q) :
      ∀ r ∈ (E.owning (more ++ stageBlocks old room out cap rows [])).ranges, Apart r q := by
    simp only [EvalCall.ranges, List.forall_mem_cons] at outer ⊢
    exact ⟨outer.1, outer.2.1, outer.2.2.1, fun b mem => (List.mem_append.mp mem).elim
      (fun mem => outer.2.2.2 b (own b mem)) (inner b)⟩
  have code : ∀ b ∈ stageBlocks old room out cap rows [], Apart b (E.data, E.code.length) :=
    h.scriptApart fixed
  have script : ∀ b ∈ stageBlocks old room out cap rows [], Apart b (E.script, 32) :=
    h.objectApart fixed
  have object : Core.Storage m E.script E.data E.code.length := h.object fixed
  exact { fixed with
    object := object
    objectOwned := trail.keeps.owned fixed.objectOwned
      (Clear.apart (r := (E.script, 32)) fixed.objectClear)
    objectClear := ranges fixed.objectClear script
    owned := owned
    clear := ranges fixed.clear code
    bytes := bytes }

/-- The same for a step that changes only blocks of EvalScript. -/
theorem Stage.fixed (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows []) :
    EvalFixed p H lib S base m fs (E.owning (stageBlocks old room out cap rows [])) :=
  h.fixedWith (more := []) fixed (by simp)

/-- The state holds from the current memory on. The step may also change the
blocks `more` of the caller. -/
theorem Stage.restartWith (h : Stage H S base start E mine k m n old room last out cap rows [])
    (more : List (Word × Nat)) :
    Stage H S base m (E.owning (more ++ stageBlocks old room out cap rows [])) mine k m n old room
      last out cap rows [] :=
  { h with
    trail := ⟨stageBlocks old room out cap rows [] ++ [], HeapTrail.start.listed fun b mem => by
      simp [EvalCall.ranges, EvalCall.owning, mem], fun b mem => List.mem_append_left _ mem⟩ }

/-- The same for a step that changes only blocks of EvalScript. -/
theorem Stage.restart (h : Stage H S base start E mine k m n old room last out cap rows []) :
    Stage H S base m (E.owning (stageBlocks old room out cap rows [])) mine k m n old room last out
      cap rows [] := h.restartWith []

/-- Changes since the restart are changes since the old start. -/
theorem EvalCall.resume (trail : HeapTrail H E.ranges start m news)
    (own : ∀ b ∈ blocks, b ∈ E.ranges ∨ b ∈ news)
    (later : HeapTrail H (E.owning blocks).ranges m heap more) :
    HeapTrail H E.ranges start heap (more ++ news) := by
  refine trail.trans later fun q mem => ?_
  change q ∈ E.range :: (E.vec, 24) :: (E.err, 4) :: blocks at mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | mem
  · exact ⟨_, by simp [EvalCall.ranges], .refl⟩
  · exact ⟨_, by simp [EvalCall.ranges], .refl⟩
  · exact ⟨_, by simp [EvalCall.ranges], .refl⟩
  · exact ⟨q, List.mem_append.mpr (own q mem), .refl⟩

/-- A state since the restart is a state since the old start. -/
theorem Stage.resume (trail : HeapTrail H E.ranges start m news)
    (own : ∀ b ∈ blocks, b ∈ E.ranges ∨ b ∈ news)
    (h : Stage H S base m (E.owning blocks) mine k heap n old room last out cap rows temp) :
    Stage H S base start E mine k heap n old room last out cap rows temp := by
  obtain ⟨more, later, listed⟩ := h.trail
  exact { h with
    trail := ⟨more ++ news, EvalCall.resume trail own later, fun b mem =>
      List.mem_append_left _ (listed b mem)⟩ }

end BtcLean.Impl.ISA.X86.Interpreter
