import BtcLean.Impl.ISA.X86.InterpreterItem

/-!
  # The state after a push onto a full stack on x86-64

  Checked claims:
  * `Stage.grow`: a call of the insertion adds one element. The outer block
    is replaced by one of twice the size.
  * A temporary vector in the frame survives this call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out array a t item back o : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u v : State} {post : State → Prop}

/-- The state after the growing insertion. -/
theorem Stage.regrown (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine j m n old room last out cap rows temp)
    (trail : HeapTrail H (growRanges (E.sp - 112#64) E.vec out cap) m heap
      (scriptBlocks a c ++ [(array, 24 * grown rows.length)]))
    (work : HeapWork H S base heap (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, c, bytes⟩]) ++ (scriptBlocks old room ++ (temp ++ mine))) k)
    (stack : StackVector heap E.vec array (grown rows.length) (rows ++ [⟨a, c, bytes⟩]))
    (short : bytes.length ≤ 520) :
    Stage H S base start E mine k heap n old room last array (grown rows.length)
      (rows ++ [⟨a, c, bytes⟩]) temp := by
  have size : 24 * grown rows.length ≠ 0 := by unfold grown; omega
  have away := (h.away fixed.inside).2
  have low := E.slots (os := growSlots) (by decide)
  have outer (b : Word × Nat) (mem : b ∈ scriptBlocks out (24 * cap)) :
      b ∈ stageBlocks old room out cap rows temp := by simp [stageBlocks, stackBlocks, mem]
  have keep := trail.keeps
  rw [growRanges, ← List.singleton_append, ← growSlots_spots] at keep
  have slots : ∀ r ∈ spots E.sp growSlots ++ (E.vec, 24) :: scriptBlocks out (24 * cap),
      ∀ z ∈ spots E.sp stageSlots, Apart r z := by
    intro r mem z mem'
    have part := E.slots stageSlots_fit z mem'
    rcases List.mem_append.mp mem with mem | mem
    · exact spots_apart (os := growSlots) (by decide) r mem z mem'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fixed.apart.mono part).symm
    · exact (h.work.away r (List.mem_append_left _ (outer r mem))).mono_right
        (part.trans fixed.frame.inside)
  have pairs := List.pairwise_append.mp h.work.apart
  obtain ⟨cells, count, payload⟩ := h.locals fixed keep
    (fun r mem z mem' => slots r mem z (List.mem_cons_of_mem _ mem'))
    ((keep.read (h.work.owned (r := (E.sp + 112#64, 4))
      ⟨S, List.mem_cons_self, fixed.frame.slot 112#64 4 (by decide)⟩)
      (Clear.apart (r := (E.sp + 112#64, 4)) fun r mem => slots r mem _
        (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))).trans
      (h.cells (112#64, 4, E.closed) (by simp [EvalCall.cells])))
    (fun r mem b mem' => by
      have own : b ∈ stageBlocks old room out cap rows temp := List.mem_append_left _ mem'
      rcases List.mem_append.mp mem with mem | mem
      · exact (h.away ((low r mem).trans fixed.frame.inside)).2 b own
      rcases List.mem_cons.mp mem with rfl | mem
      · exact away b own
      · exact ((List.pairwise_append.mp pairs.1).2.2 b mem' r (by simp [stackBlocks, mem])).symm)
  obtain ⟨news, before, own⟩ := h.trail
  refine ⟨cells, count, payload, stack, ?_, work.perm ?_, _, before.trans trail ?_, ?_⟩
  · intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.short r mem
    · exact List.mem_singleton.mp mem ▸ short
  · simp only [stageBlocks, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  · rw [growRanges, ← List.singleton_append, ← growSlots_spots]
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨E.range, by simp [EvalCall.ranges], low r mem⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp [EvalCall.ranges], .refl⟩
    · exact ⟨r, List.mem_append_right _ (own r (outer r mem)), .refl⟩
  · intro b mem
    simp only [stageBlocks, stackBlocks, rowBlocks_snoc, blocks_some size, List.mem_append,
      List.mem_singleton] at mem ⊢
    rcases mem with mem | (mem | mem | mem) | mem
    · exact .inr (own b (by simp [stageBlocks, mem]))
    · exact .inl (.inr mem)
    · exact .inr (own b (by simp [stageBlocks, stackBlocks, mem]))
    · exact .inl (.inl mem)
    · exact .inr (own b (by simp [stageBlocks, mem]))

/-- What follows the insertion. -/
def Inserted (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine temp : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (out : Word) (cap : Nat) (rows : List StackRow) (bytes : List UInt8) (g : Nat → Word)
    (back : Word) (before : Memory) : Prop :=
  ∀ v array a, CallSite E.sp fs g back v →
    H.Keeps (growRanges (E.sp - 112#64) E.vec out cap) before v.mem →
    Stage H S base start E mine k v.mem n old room last array (grown rows.length)
      (rows ++ [⟨a, bytes.length, bytes⟩]) temp → Served p lib post v

/-- A call of the insertion with a full stack. -/
theorem Stage.grow (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1 + units (24 * grown rows.length)) u.mem n old room last
      out cap rows temp)
    (source : Item p H S E u.mem out cap item t c bytes)
    (call : Calling E.sp fs g m growEntry back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (dst : u.regs 7 = E.vec)
    (pos : u.regs 6 = out + word (24 * rows.length)) (src : u.regs 2 = item)
    (full : rows.length = cap) (few : rows.length ≤ 4000256) (short : bytes.length ≤ 520)
    (next : Inserted p H lib post S base start fs E mine temp k n old room last out cap rows bytes
      g back u.mem) : Served p lib post u := by
  have eq : E.sp - 112#64 + 112#64 = E.sp := BitVec.sub_add_cancel _ _
  have innerFrame : StackFrame S 4104 112 (E.sp - 112#64) :=
    fixed.frame.callee eq.symm (by decide) (by decide) (by decide)
  have frameLow : Part (growRange (E.sp - 112#64)) E.range := by
    have := E.slots (os := growSlots) (by decide)
    rw [growSlots_spots] at this
    exact this _ (List.mem_singleton_self _)
  have request : GrowCall p H S fs (E.sp - 112#64) g m back E.vec out cap rows item t c bytes u :=
    { source with
      call := eq.symm ▸ call
      direction := df
      dst := dst
      pos := pos
      src := src
      stack := h.stack
      full := full
      small := by omega
      inside := fixed.inside
      apart := fixed.apart.mono frameLow
      short := short }
  refine growStack (mine := scriptBlocks old room ++ (temp ++ mine)) fixed.ses fixed.linked
    innerFrame request user (h.work.perm ?_) fun v array a site trail work stack =>
      next v array a (eq ▸ site) trail.keeps (h.regrown fixed trail work stack short)
  simp only [stageBlocks, List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

end BtcLean.Impl.ISA.X86.Interpreter
