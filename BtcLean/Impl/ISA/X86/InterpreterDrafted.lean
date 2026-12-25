import BtcLean.Impl.ISA.X86.InterpreterPlaces

/-!
  # A copied element without its last pointer on x86-64

  The code writes the end of the contents only after the copy. Until then
  the header is not complete.

  Checked claims:
  * `Drafted.slot`: with the end of the contents the header is a vector in the
    frame.
  * `Drafted.push`: with the end of the contents and the new end of the stack
    the copy is the top element.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The block at `t` holds a copy of `bytes`, and the header at `D` has the
start and the end of the block. -/
structure Drafted {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (n : Nat)
    (old : Word) (room : Nat) (last : List UInt8) (out : Word) (cap : Nat)
    (rows : List StackRow) (vs : List Spare) (D t : Word) (bytes : List UInt8) : Prop where
  /-- The state of the handler. -/
  loaded : Loaded H S base start E mine k m n old room last out cap rows vs
    (scriptBlocks t bytes.length)
  /-- The start of the block. -/
  first : readLE m D 8 = t
  /-- Its end. -/
  stop : readLE m (D + 16#64) 8 = t + word bytes.length
  /-- Only an empty copy has a null pointer. -/
  null : bytes.length = 0 ↔ t = 0
  /-- The contents. -/
  data : ShaReply.argument m t (word bytes.length) = bytes
  /-- The copy is not longer than an element. -/
  short : bytes.length ≤ 520

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out t D o : Word} {E : EvalCall}
  {mine os zs : List (Word × Nat)} {k n room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare}

/-- The contents survive changes in the frame. -/
private theorem Drafted.contents
    (h : Drafted H S base start E mine k m n old room last out cap rows vs D t bytes)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    ShaReply.argument heap t (word bytes.length) = bytes := by
  have short := h.short
  refine Eq.trans ?_ h.data
  by_cases none : bytes.length = 0
  · simp [none, ShaReply.argument, word]
  refine keep.argument ?_
  rw [Counts.value (by omega)]
  refine Clear.apart (r := (t, bytes.length)) fun r mem => ?_
  exact ((h.loaded.stage.tempAway (List.mem_append_left _ (by simp [blocks_some none]))).mono_right
    ((E.slots fit r mem).trans fixed.frame.inside)).symm

/-- The copy in the frame is complete. The code may also have cleared the
slot of the next vector. -/
theorem Drafted.slot (h : Drafted H S base start E mine k m n old room last out cap rows vs
      (E.sp + o) t bytes) (fixed : EvalFixed p H lib S base start fs E)
    (mem : (o, 24) ∈ spareSlots) (keep : Changes (spots E.sp os) m heap)
    (names : vs.map Spare.header = zs) (free : (o, 24) ∉ zs)
    (gap : ∀ o ∈ os, ∀ z ∈ zs, SlotsApart o z)
    (own : ∀ r ∈ os, SlotsApart r (o, 8) ∧ SlotsApart r (o + 16#64, 8))
    (state : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (end_ : readLE heap (E.sp + o + 8#64) 8 = t + word bytes.length) :
    Loaded H S base start E mine k heap n old room last out cap rows (⟨o, t, bytes⟩ :: vs) [] := by
  have done := h.loaded.changes fixed keep names gap state fit
  have short := h.short
  have clear (z : Word) (apart : ∀ r ∈ os, SlotsApart r (z, 8)) :
      Clear (spots E.sp os) (E.sp + z) 8 := .apart (r := (E.sp + z, 8)) fun r own' => by
    obtain ⟨q, mem', rfl⟩ := List.mem_map.mp own'
    exact (apart q mem').spots
  refine ⟨by simpa [Spare.blocks] using done.stage, List.forall_mem_cons.mpr
    ⟨⟨(keep.read (clear o fun r mem => (own r mem).1)).trans h.first, end_, ?_, le_rfl, ?_, h.null,
      h.contents fixed keep fit⟩, done.vecs⟩, List.forall_mem_cons.mpr ⟨mem, done.slots⟩, ?_⟩
  · have := keep.read (clear (o + 16#64) fun r mem => (own r mem).2)
    rw [← BitVec.add_assoc] at this
    exact this.trans h.stop
  · dsimp only
    omega
  · rw [List.map_cons, List.nodup_cons, names]
    exact ⟨free, names ▸ done.nodup⟩

/-- The copy on the stack is complete. -/
theorem Drafted.push (h : Drafted H S base start E mine k m n old room last out cap rows vs
      (nextPlace out rows) t bytes) (fixed : EvalFixed p H lib S base start fs E)
    (some : rows.length < cap) (keep : Changes (pushRanges E out rows callSlots) m heap)
    (first : readLE heap (nextPlace out rows) 8 = readLE m (nextPlace out rows) 8)
    (stop : readLE heap (nextPlace out rows + 16#64) 8 = readLE m (nextPlace out rows + 16#64) 8)
    (end_ : readLE heap (nextPlace out rows + 8#64) 8 = t + word bytes.length)
    (top : readLE heap (E.vec + 8#64) 8 = nextPlace out rows + 24#64) :
    Loaded H S base start E mine k heap n old room last out cap
      (rows ++ [⟨t, bytes.length, bytes⟩]) vs [] := by
  have cond : ∀ o ∈ callSlots, SlotsApart o (112#64, 4) := fun o mem =>
    call_state o mem _ List.mem_cons_self
  have stage := h.loaded.stage.publish fixed some keep
    (fun o mem z own => call_state o mem z (List.mem_cons_of_mem _ own)) call_fit
    (h.loaded.stage.skipKept fixed some keep cond) (first.trans h.first) end_ (stop.trans h.stop)
    rfl h.null h.short h.data top
  refine ⟨by simpa using stage, fun v mem => ?_, h.loaded.slots, h.loaded.nodup⟩
  obtain ⟨inner, part, -⟩ := nextPlace_inside h.loaded.stage some
  refine h.loaded.stage.vectorPush (os := callSlots) fixed (h.loaded.vecs v mem)
    (Spare.fit (h.loaded.slots v mem)) (Loaded.own mem) some (.changes keep ?_) (fun r mem => mem)
    (fun z own => call_spare z own _ (h.loaded.slots v mem)) call_fit
  exact List.forall_mem_cons.mpr ⟨h.loaded.stage.work.owned (r := (nextPlace out rows, 24))
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ inner), part⟩, List.forall_mem_cons.mpr
      ⟨h.loaded.stage.work.owned (r := (E.vec + 8#64, 8)) ⟨S, List.mem_cons_self,
        (vecEnd E).trans fixed.inside⟩, fixed.frame.owned h.loaded.stage.work call_fit⟩⟩

end BtcLean.Impl.ISA.X86.Interpreter
