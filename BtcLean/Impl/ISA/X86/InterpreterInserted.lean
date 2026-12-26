import BtcLean.Impl.ISA.X86.InterpreterInsertStack
import BtcLean.Impl.ISA.X86.InterpreterLoaded
import BtcLean.Impl.ISA.X86.InterpreterRegrown

/-!
  # The interpreter after an insertion into a full stack on x86-64

  A handler inserts the copy that is in one of its vectors. The frame of the
  insertion lies below the handler's frame.

  Checked claims:
  * `Loaded.insert`: the larger stack has the copy at its place. The local
    variables and all vectors of the handler are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {Code : Memory → Prop} {P : InsertPlan} {base start m heap : Memory}
  {fs old out array a t item low back slot : Word}
  {E : EvalCall} {mine temp : List (Word × Nat)} {size i k n room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare} {g : Nat → Word}
  {u : State} {post : State → Prop}

/-- The slots of an insertion with the stack pointer `E.sp + low`. -/
def insertSlots (low : Word) : List (Word × Nat) := [(low + 18446744073709547512#64, 4216)]

/-- The frame of the insertion misses the state and the vectors. -/
def InsertRoom (low : Word) (size : Nat) : Prop :=
  low + BitVec.ofNat 64 size = 0 ∧ size % 16 = 0 ∧ size ≤ 112 ∧
    (∀ o ∈ insertSlots low, (o.1 + 65760#64).toNat + o.2 ≤ 67616) ∧
    (∀ o ∈ insertSlots low, ∀ z ∈ stageSlots, SlotsApart o z) ∧
    ∀ o ∈ insertSlots low, ∀ z ∈ spareSlots, SlotsApart o z

instance (low : Word) (size : Nat) : Decidable (InsertRoom low size) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The range of the insertion as a slot of the handler's frame. -/
theorem insertSlots_spots : spots E.sp (insertSlots low) = [growRange (E.sp + low)] := by
  simp only [insertSlots, spots, List.map_cons, List.map_nil, growRange, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  rfl

private theorem ranges_slots : growRanges (E.sp + low) E.vec out cap =
    spots E.sp (insertSlots low) ++ (E.vec, 24) :: scriptBlocks out (24 * cap) := by
  rw [insertSlots_spots]
  rfl

/-- The state after the insertion. -/
private theorem Stage.inserted (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (free : InsertRoom low size)
    (trail : HeapTrail H (growRanges (E.sp + low) E.vec out cap) m heap
      (scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)]))
    {j : Nat} (work : HeapWork H S base heap (stackBlocks array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) ++
        (scriptBlocks old room ++ (temp ++ mine))) j)
    (stack : StackVector heap E.vec array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩))
    (short : bytes.length ≤ 520) :
    Stage H S base start E mine j heap n old room last array (grown rows.length)
      (insertRow rows i ⟨a, bytes.length, bytes⟩) temp := by
  have size : 24 * grown rows.length ≠ 0 := by unfold grown; omega
  have away := (h.away fixed.inside).2
  have below := E.slots free.2.2.2.1
  have outer (b : Word × Nat) (mem : b ∈ scriptBlocks out (24 * cap)) :
      b ∈ stageBlocks old room out cap rows temp := by simp [stageBlocks, stackBlocks, mem]
  have keep := trail.keeps
  rw [ranges_slots] at keep
  have slots : ∀ r ∈ spots E.sp (insertSlots low) ++ (E.vec, 24) :: scriptBlocks out (24 * cap),
      ∀ z ∈ spots E.sp stageSlots, Apart r z := by
    intro r mem z mem'
    have part := E.slots stageSlots_fit z mem'
    rcases List.mem_append.mp mem with mem | mem
    · exact spots_apart free.2.2.2.2.1 r mem z mem'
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
      · exact (h.away ((below r mem).trans fixed.frame.inside)).2 b own
      rcases List.mem_cons.mp mem with rfl | mem
      · exact away b own
      · exact ((List.pairwise_append.mp pairs.1).2.2 b mem' r (by simp [stackBlocks, mem])).symm)
  obtain ⟨news, before, own⟩ := h.trail
  refine ⟨cells, count, payload, stack, ?_, work.perm ?_, _, before.trans trail ?_, ?_⟩
  · intro r mem
    rcases insertRow_mem mem with rfl | mem
    · exact short
    · exact h.short r mem
  · simp only [stageBlocks, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  · rw [ranges_slots]
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨E.range, by simp [EvalCall.ranges], below r mem⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp [EvalCall.ranges], .refl⟩
    · exact ⟨r, List.mem_append_right _ (own r (outer r mem)), .refl⟩
  · intro b mem
    simp only [stageBlocks, stackBlocks, blocks_some size, List.mem_append,
      List.mem_singleton] at mem ⊢
    rcases mem with mem | (mem | mem) | mem
    · exact .inr (own b (by simp [stageBlocks, mem]))
    · exact .inl (.inr mem)
    · rcases List.mem_append.mp ((rowBlocks_insert rows i _).mem_iff.mp mem) with mem | mem
      · exact .inl (.inl mem)
      · exact .inr (own b (by simp [stageBlocks, stackBlocks, mem]))
    · exact .inr (own b (by simp [stageBlocks, mem]))

/-- The insertion does not change the vector. -/
private theorem Loaded.clearSpare (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs [])
    (free : InsertRoom low size) {v : Spare} (mem : v ∈ vs) :
    (∀ r ∈ growRanges (E.sp + low) E.vec out cap, Apart r (E.sp + v.slot, 24)) ∧
      ∀ r ∈ growRanges (E.sp + low) E.vec out cap, ∀ b ∈ v.blocks, Apart r b := by
  have part := E.slot v.slot 24 (Spare.fit (h.slots v mem))
  have below := E.slots free.2.2.2.1
  have outer (r : Word × Nat) (own : r ∈ scriptBlocks out (24 * cap)) :
      r ∈ stageBlocks old room out cap rows ([] ++ vs.flatMap Spare.blocks) := by
    simp [stageBlocks, stackBlocks, own]
  rw [ranges_slots]
  constructor
  · intro r own
    rcases List.mem_append.mp own with own | own
    · exact spots_apart (zs := [v.header]) (fun o own z mem' => free.2.2.2.2.2 o own z
        (List.mem_singleton.mp mem' ▸ h.slots v mem)) r own _ (by simp [spots, Spare.header])
    rcases List.mem_cons.mp own with rfl | own
    · exact (fixed.apart.mono part).symm
    · exact (h.stage.work.away r (List.mem_append_left _ (outer r own))).mono_right
        (part.trans fixed.frame.inside)
  · intro r own b inside
    have temp : b ∈ vs.flatMap Spare.blocks := List.mem_flatMap.mpr ⟨v, mem, inside⟩
    have mine' : b ∈ stageBlocks old room out cap rows ([] ++ vs.flatMap Spare.blocks) := by
      simp only [stageBlocks, List.mem_append]
      exact .inr (.inr (.inr temp))
    rcases List.mem_append.mp own with own | own
    · exact (h.stage.away ((below r own).trans fixed.frame.inside)).2 b mine'
    rcases List.mem_cons.mp own with rfl | own
    · exact (h.stage.away fixed.inside).2 b mine'
    · have pairs := (List.pairwise_append.mp h.stage.work.apart).1
      rw [stageBlocks, stackBlocks] at pairs
      exact (List.pairwise_append.mp (List.pairwise_append.mp pairs).2.1).2.2 r (by simp [own]) b
        (by simpa using temp)

/-- An insertion of one of the vectors into a full stack. -/
theorem Loaded.insert (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1 + units (24 * grown rows.length)) u.mem n old room last
      out cap rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (free : InsertRoom low size)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P fs (E.sp + low) E.vec out (E.sp + slot) t E.guard back g size i
      rows.length bytes.length) (df : u.directionFlag = false)
    (full : rows.length = cap) (few : rows.length ≤ 4000256) (le : i ≤ rows.length)
    (enter : CheckedArrives p u (fun t => ∃ m0,
      Calling (E.sp + low) fs P.outerRegs m0 (HeapService.new).base P.outerBack t ∧
      t.regs 7 = word (24 * grown rows.length) ∧
      Changes [insertFrame (E.sp + low)] u.mem t.mem ∧ Slots t.mem (E.sp + low) P.outerVals))
    (next : ∀ v out' cap' a, CallSite E.sp fs g back v →
      Loaded H S base start E mine k v.mem n old room last out' cap'
        (insertRow rows i ⟨a, bytes.length, bytes⟩) vs [] → Served p lib post v) :
    Served p lib post u := by
  have eq : E.sp + low + BitVec.ofNat 64 size = E.sp := by
    rw [BitVec.add_assoc, free.1]
    exact BitVec.add_zero _
  have inner := (fixed.frame.callee (low := 4104) eq.symm free.2.1 (by have := free.2.2.1; omega)
    (by decide)).aligned
  have below := E.slots free.2.2.2.1
  have frameLow : Part (growRange (E.sp + low)) E.range := by
    rw [insertSlots_spots] at below
    exact below _ (List.mem_singleton_self _)
  have frame : StackFrame S 4104 112 (E.sp + low) := ⟨inner, frameLow.trans fixed.frame.inside⟩
  obtain ⟨clearHeader, clearBlock⟩ := h.clearSpare fixed free mem
  have vec := h.vecs _ mem
  have fit := Spare.fit (h.slots _ mem)
  have inS := fixed.frame.slot slot 24 fit
  have head : UserSpan p.readable (E.sp + slot) 16 := span_part (S := (E.sp + slot, 24))
    ((fixed.frame.room fixed.ses (by decide)).load slot 24 fit) (Part.head (by decide))
    (by decide : 16 < 2 ^ 47)
  have contents : UserSpan p.readable t bytes.length ∧ Apart S (t, bytes.length) ∧
      H.Owned u.mem t bytes.length ∧
      ∀ r ∈ growRanges (E.sp + low) E.vec out cap, Apart r (t, bytes.length) := by
    by_cases none : bytes.length = 0
    · have null (q : Word × Nat) : Apart q (t, bytes.length) := by
        intro x _ hit
        rw [none] at hit
        exact absurd hit (Nat.not_lt_zero _)
      have := t.isLt
      exact ⟨⟨by omega, fun i lt => by omega⟩, null S, fun i lt => by omega, fun r _ => null r⟩
    · have own : (t, bytes.length) ∈ (⟨slot, t, bytes⟩ : Spare).blocks := by
        simp [Spare.blocks, blocks_some none]
      have mine' : (t, bytes.length) ∈ stageBlocks old room out cap rows
          ([] ++ vs.flatMap Spare.blocks) ++ mine := by
        simp only [stageBlocks, List.mem_append]
        exact .inl (.inr (.inr (.inr (List.mem_flatMap.mpr ⟨_, mem, own⟩))))
      exact ⟨fixed.ses.readable h.stage.work (r := (t, bytes.length))
        ⟨_, List.mem_cons_of_mem _ mine', .refl⟩ (by dsimp only; omega),
        (h.stage.work.away _ mine').symm,
        h.stage.work.owned (r := (t, bytes.length)) ⟨_, List.mem_cons_of_mem _ mine', .refl⟩,
        fun r own' => clearBlock r own' _ own⟩
  have request : Insertion p H S (E.sp + low) u.mem E.vec out cap rows i (E.sp + slot) t
      bytes.length bytes :=
    { stack := h.stage.stack
      full := full
      small := by omega
      place := le
      inside := fixed.inside
      apart := fixed.apart.mono frameLow
      source := vec
      short := short
      header := head
      contents := contents.1
      headerOwned := h.stage.work.owned (r := (E.sp + slot, 24)) ⟨S, List.mem_cons_self, inS⟩
      contentsAway := contents.2.1
      contentsOwned := contents.2.2.1
      headerClear := clearHeader
      contentsClear := contents.2.2.2 }
  refine insertStack (mine := scriptBlocks old room ++ (([] ++ vs.flatMap Spare.blocks) ++ mine))
    fixed.ses codeW (fixed.guard.symm ▸ code) frame request (h.stage.work.perm ?_) df enter
    fun v array a site trail work stack => ?_
  · simp only [stageBlocks, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  · refine next v array _ a (eq ▸ site) (h.keeps fixed (more' := [])
      (h.stage.inserted fixed free trail work stack short) trail.keeps ?_ ?_)
    · exact fun r own v own' => (h.clearSpare fixed free own').1 r own
    · intro r own b own'
      obtain ⟨v, mem', inside⟩ := List.mem_flatMap.mp own'
      exact (h.clearSpare fixed free mem').2 r own b inside

end BtcLean.Impl.ISA.X86.Interpreter
