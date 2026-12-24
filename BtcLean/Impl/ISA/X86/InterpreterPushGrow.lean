import BtcLean.Impl.ISA.X86.InterpreterReset
import BtcLean.Impl.ISA.X86.InterpreterGrowStack
import BtcLean.Impl.ISA.X86.InterpreterPushFit
import BtcLean.Impl.ISA.X86.InterpreterPushGrowCode

/-!
  # A push onto any script stack on x86-64

  A full outer block is replaced by one of twice the size.

  Checked claims:
  * `pushOpcode`: the handler reaches the size check with the payload on the
    stack. It uses at most two requests.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out array a : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k j n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u v : State} {post : State → Prop}

/-- The slots that the growing insertion may change. -/
def growSlots : List (Word × Nat) := [(18446744073709547400#64, 4216)]

/-- They lie below the body. -/
theorem growSlots_spots : spots E.sp growSlots = [growRange (E.sp - 112#64)] := by
  simp only [growSlots, spots, List.map_cons, List.map_nil, growRange, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  rfl

/-- The state after the growing insertion. -/
theorem Stage.regrown (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine j m n old room last out cap rows [])
    (trail : HeapTrail H (growRanges (E.sp - 112#64) E.vec out cap) m heap
      (scriptBlocks a c ++ [(array, 24 * grown rows.length)]))
    (work : HeapWork H S base heap (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, c, bytes⟩]) ++ (scriptBlocks old room ++ mine)) k)
    (stack : StackVector heap E.vec array (grown rows.length) (rows ++ [⟨a, c, bytes⟩]))
    (short : bytes.length ≤ 520) :
    Stage H S base start E mine k heap n old room last array (grown rows.length)
      (rows ++ [⟨a, c, bytes⟩]) [] := by
  have size : 24 * grown rows.length ≠ 0 := by unfold grown; omega
  have away := (h.away fixed.inside).2
  have low := E.slots (os := growSlots) (by decide)
  have outer (b : Word × Nat) (mem : b ∈ scriptBlocks out (24 * cap)) :
      b ∈ stageBlocks old room out cap rows [] := by simp [stageBlocks, stackBlocks, mem]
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
      (h.cells (112#64, 4, 4294967295#64) (by simp [EvalCall.cells])))
    (fun r mem b mem' => by
      have own : b ∈ stageBlocks old room out cap rows [] := List.mem_append_left _ mem'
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
  · simp only [stageBlocks, List.append_nil, List.append_assoc]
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
      List.mem_singleton, List.append_nil] at mem ⊢
    rcases mem with mem | mem | mem | mem
    · exact .inr (own b (by simp [stageBlocks, mem]))
    · exact .inl (.inr mem)
    · exact .inr (own b (by simp [stageBlocks, stackBlocks, mem]))
    · exact .inl (.inl mem)

/-- The payload is apart from everything that the growing insertion changes. -/
private theorem payload_clear (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows []) :
    (∀ r ∈ growRanges (E.sp - 112#64) E.vec out cap, Apart r (E.sp + 288#64, 24)) ∧
      ∀ r ∈ growRanges (E.sp - 112#64) E.vec out cap, Apart r (old, last.length) := by
  have low := E.slots (os := growSlots) (by decide)
  have slot := E.slot 288#64 24 (by decide)
  have outer (b : Word × Nat) (mem : b ∈ scriptBlocks out (24 * cap)) :
      b ∈ stageBlocks old room out cap rows [] := by simp [stageBlocks, stackBlocks, mem]
  have pairs := (List.pairwise_append.mp (List.pairwise_append.mp h.work.apart).1).2.2
  rw [growRanges, ← List.singleton_append, ← growSlots_spots]
  constructor
  · intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact spots_apart (os := growSlots) (zs := [(288#64, 24)]) (by decide) r mem _
        (List.mem_singleton_self _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fixed.apart.mono slot).symm
    · exact (h.work.away r (List.mem_append_left _ (outer r mem))).mono_right
        (slot.trans fixed.frame.inside)
  · by_cases none : last = []
    · intro r _ x _ hit
      rw [none] at hit
      exact absurd hit (Nat.not_lt_zero _)
    obtain ⟨b, mem', part⟩ := h.payload.inside none
    have own : b ∈ stageBlocks old room out cap rows [] := List.mem_append_left _ mem'
    refine fun r mem => Apart.mono_right ?_ part
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.away ((low r mem).trans fixed.frame.inside)).2 b own
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (h.away fixed.inside).2 b own
    · exact (pairs b mem' r (by simp [stackBlocks, mem])).symm

/-- The payload can be read, is in use and is not on the shared stack. -/
private theorem payload_access (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows []) :
    UserSpan p.readable old last.length ∧ H.Owned m old last.length ∧
      Apart S (old, last.length) := by
  by_cases none : last = []
  · have null : (old, last.length).2 = 0 := by simp [none]
    refine ⟨?_, fun i lt => by simp [none] at lt, fun x _ hit => ?_⟩
    · have := old.isLt
      refine ⟨?_, fun i lt => by simp [none] at lt⟩
      rw [none, List.length_nil]
      omega
    · rw [Hits, null] at hit
      exact absurd hit (Nat.not_lt_zero _)
  · obtain ⟨b, mem', part⟩ := h.payload.inside none
    have own : b ∈ stageBlocks old room out cap rows [] ++ mine :=
      List.mem_append_left _ (List.mem_append_left _ mem')
    have := h.payload.fits
    have := h.payload.small
    exact ⟨fixed.ses.readable h.work (r := (old, last.length))
        ⟨b, List.mem_cons_of_mem _ own, part⟩ (by dsimp only; omega),
      h.work.owned (r := (old, last.length)) ⟨b, List.mem_cons_of_mem _ own, part⟩,
      ((h.work.away b own).mono part).symm⟩

/-- A push onto a full stack. -/
private theorem pushRegrown (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap rows [])
    (full : rows.length = cap) (few : rows.length ≤ 682)
    (site : EvalSite fs E (evalEntry + 1754) u) (short : last.length ≤ 520)
    (next : Checking p H lib post S base start fs E mine k n (last :: stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells])
  have itemAt := cell 136#64 8 (E.sp + 288#64) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, call, dst, pos, src⟩ := pushFull (f := f) (fs := fsV) linked room' top frame
    vecAt itemAt readVec h.stack.last (full ▸ h.stack.stop)
  have dfT := path.direction.trans df
  have stage : Stage H S base start E mine (k + 2) t.mem n old room last out cap rows [] :=
    h.changes fixed (link_changes call) (by decide) (by decide)
  have eq : E.sp - 112#64 + 112#64 = E.sp := BitVec.sub_add_cancel _ _
  have innerFrame : StackFrame S 4104 112 (E.sp - 112#64) :=
    fixed.frame.callee eq.symm (by decide) (by decide) (by decide)
  have clear := payload_clear fixed stage
  have access := payload_access fixed stage
  have slot := E.slot 288#64 24 (by decide)
  have frameLow : Part (growRange (E.sp - 112#64)) E.range := by
    have := E.slots (os := growSlots) (by decide)
    rw [growSlots_spots] at this
    exact this _ (List.mem_singleton_self _)
  have request : GrowCall p H S fsV (E.sp - 112#64) (put r 3 E.vec) m (evalEntry + 2111) E.vec out
      cap rows (E.sp + 288#64) old room last t :=
    { call := eq.symm ▸ call
      direction := dfT
      dst := dst
      pos := pos.trans (by rw [full])
      src := src
      stack := stage.stack
      full := full
      small := by omega
      inside := fixed.inside
      apart := fixed.apart.mono frameLow
      source := stage.payload
      short := short
      header := span_part (S := (E.sp + 288#64, 24)) (room'.load 288#64 24 (by decide))
        (Part.head (by decide)) (by decide : 16 < 2 ^ 47)
      contents := access.1
      headerOwned := stage.work.owned (r := (E.sp + 288#64, 24))
        ⟨S, List.mem_cons_self, slot.trans fixed.frame.inside⟩
      contentsAway := access.2.2
      contentsOwned := access.2.1
      headerClear := clear.1
      contentsClear := clear.2 }
  refine .code path (growStack (mine := scriptBlocks old room ++ mine) fixed.ses fixed.linked
    innerFrame request (by decide) (stage.work.perm ?_) fun v array a siteV trail work stack => ?_)
  · simp only [stageBlocks, List.append_nil, List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  have stageV := stage.regrown fixed trail work stack short
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have cellV (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE v.mem (E.sp + o) i = w := stageV.cells _ mem
  have alt := cellV 320#64 8 0 (by simp [EvalCall.cells])
  have altEnd := cellV 328#64 8 0 (by simp [EvalCall.cells])
  rw [eq] at siteV
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, topZ, frameZ, scriptZ, r13, r15, r2, keep, cond⟩ :=
    pushGrown (f := fV) (fs := fsW) linkedV room' topV (keptV.2.1.trans frame) keptV.1 readVec
      stack.first (count := rows.length + 1) (by simpa using stack.last) (by omega) fixed.apart alt
      altEnd
  refine .code pathZ (next z old room last array _
    (rows ++ [{ ptr := a, cap := last.length, bytes := last }]) ⟨pcZ, topZ, frameZ,
    scriptZ.trans (keptV.2.2.1.trans script), tlsZ, pathZ.direction.trans dfV⟩ r13 r15
    (by simpa using r2) stackItems_snoc
    (stageV.reset fixed keep (by decide) (by decide) cond))

/-- The push handler from its first instruction to the size check. -/
theorem pushOpcode (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap rows [])
    (few : rows.length ≤ 682) (site : EvalSite fs E (evalEntry + 1754) u)
    (short : last.length ≤ 520)
    (next : Checking p H lib post S base start fs E mine k n (last :: stackItems rows)) :
    Served p lib post u := by
  by_cases full : rows.length = cap
  · exact pushRegrown fixed h full few site short next
  · have := h.stack.fits
    exact pushFit fixed (h.fewer (j := 1)) (by omega) (by omega) site short next

end BtcLean.Impl.ISA.X86.Interpreter
