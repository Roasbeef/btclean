import BtcLean.Impl.ISA.X86.InterpreterReset
import BtcLean.Impl.ISA.X86.InterpreterRows

/-!
  # Temporary byte vectors in the frame of EvalScript on x86-64

  Several handlers build a vector whose header is a slot of the frame and
  whose block is a temporary block. They push a copy and release it.

  Checked claims:
  * Such a vector survives storage calls, writes to another temporary
    block and the push of an element.
  * `Stage.publish`: a filled temporary block becomes the top of the stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out t b o : Word} {E : EvalCall}
  {mine temp os rs : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {r : Word × Nat}

/-- A temporary block is in use. -/
theorem Stage.tempOwned (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (mem : r ∈ temp) : H.Owned m r.1 r.2 :=
  Heap.block_owned (h.work.live r (List.mem_append_left _ (by simp [stageBlocks, mem])))

/-- A temporary block is apart from the frame. -/
theorem Stage.tempAway (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (mem : r ∈ temp) : Apart r S :=
  h.work.away r (List.mem_append_left _ (by simp [stageBlocks, mem]))

/-- A temporary vector survives steps that miss its header and its block. -/
theorem Stage.vector (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (v : ByteVector m (E.sp + o) t c bytes)
    (slot : (o + 65760#64).toNat + 24 ≤ 67616) (own : ∀ b ∈ scriptBlocks t c, b ∈ temp)
    (keep : H.Keeps rs m heap) (gap : ∀ r ∈ rs, Apart r (E.sp + o, 24))
    (gap2 : ∀ r ∈ rs, ∀ b ∈ scriptBlocks t c, Apart r b) :
    ByteVector heap (E.sp + o) t c bytes :=
  v.keeps keep (h.work.owned (r := (E.sp + o, 24))
    ⟨S, List.mem_cons_self, fixed.frame.slot o 24 slot⟩) (fun b mem => h.tempOwned (own b mem))
    gap gap2

/-- It survives the push of an element. -/
theorem Stage.vectorPush (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (v : ByteVector m (E.sp + o) t c bytes)
    (slot : (o + 65760#64).toNat + 24 ≤ 67616) (own : ∀ b ∈ scriptBlocks t c, b ∈ temp)
    (some : rows.length < cap) (keep : H.Keeps rs m heap)
    (sub : ∀ r ∈ rs, r ∈ pushRanges E out rows os)
    (gap : ∀ z ∈ os, SlotsApart z (o, 24))
    (fit : ∀ z ∈ os, (z.1 + 65760#64).toNat + z.2 ≤ 67616) :
    ByteVector heap (E.sp + o) t c bytes := by
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have part := E.slot o 24 slot
  refine h.vector fixed v slot own (keep.mono sub) ?_ ?_
  · refine List.forall_mem_cons.mpr ⟨outer.mono_right (part.trans fixed.frame.inside),
      List.forall_mem_cons.mpr ⟨((fixed.apart.mono part).mono_right (vecEnd E)).symm, ?_⟩⟩
    intro r mem
    obtain ⟨z, own', rfl⟩ := List.mem_map.mp mem
    exact (gap z own').spots
  · refine List.forall_mem_cons.mpr ⟨fun b mem => others b (by simp [own b mem]),
      List.forall_mem_cons.mpr ⟨fun b mem => ?_, fun r mem b mem' => ?_⟩⟩
    · exact ((h.tempAway (own b mem)).mono_right ((vecEnd E).trans fixed.inside)).symm
    · exact ((h.tempAway (own b mem')).mono_right
        ((E.slots fit r mem).trans fixed.frame.inside)).symm

/-- It survives changes in another temporary block. -/
theorem Stage.vectorFill (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (v : ByteVector m (E.sp + o) t c bytes)
    (slot : (o + 65760#64).toNat + 24 ≤ 67616) (own : ∀ b ∈ scriptBlocks t c, b ∈ temp)
    (other : r ∈ temp) (gap2 : ∀ b ∈ scriptBlocks t c, Apart r b)
    (keep : H.Keeps rs m heap) (sub : ∀ q ∈ rs, q ∈ r :: spots E.sp os)
    (gap : ∀ z ∈ os, SlotsApart z (o, 24))
    (fit : ∀ z ∈ os, (z.1 + 65760#64).toNat + z.2 ≤ 67616) :
    ByteVector heap (E.sp + o) t c bytes := by
  have part := E.slot o 24 slot
  refine h.vector fixed v slot own (keep.mono sub) ?_ ?_
  · refine List.forall_mem_cons.mpr
      ⟨(h.tempAway other).mono_right (part.trans fixed.frame.inside), ?_⟩
    intro r mem
    obtain ⟨z, own', rfl⟩ := List.mem_map.mp mem
    exact (gap z own').spots
  · exact List.forall_mem_cons.mpr ⟨gap2, fun r mem b mem' =>
      ((h.tempAway (own b mem')).mono_right ((E.slots fit r mem).trans fixed.frame.inside)).symm⟩

/-- It survives changes in other slots. -/
theorem Stage.vectorSlots (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (v : ByteVector m (E.sp + o) t c bytes)
    (slot : (o + 65760#64).toNat + 24 ≤ 67616) (own : ∀ b ∈ scriptBlocks t c, b ∈ temp)
    (keep : H.Keeps (spots E.sp os) m heap) (gap : ∀ z ∈ os, SlotsApart z (o, 24))
    (fit : ∀ z ∈ os, (z.1 + 65760#64).toNat + z.2 ≤ 67616) :
    ByteVector heap (E.sp + o) t c bytes := by
  refine h.vector fixed v slot own keep (fun r mem => ?_) fun r mem b mem' =>
    ((h.tempAway (own b mem')).mono_right ((E.slots fit r mem).trans fixed.frame.inside)).symm
  obtain ⟨z, own', rfl⟩ := List.mem_map.mp mem
  exact (gap z own').spots

/-- The skip counter survives the push of an element. -/
theorem Stage.skipKept (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (some : rows.length < cap)
    (keep : Changes (pushRanges E out rows os) m heap)
    (gap : ∀ o ∈ os, SlotsApart o (112#64, 4)) :
    readLE heap (E.sp + 112#64) 4 = 4294967295#64 := by
  have part := E.slot 112#64 4 (by decide)
  refine (keep.read (Clear.apart (r := (E.sp + 112#64, 4)) (List.forall_mem_cons.mpr
    ⟨(nextPlace_apart h some).1.mono_right (part.trans fixed.frame.inside),
      List.forall_mem_cons.mpr ⟨((fixed.apart.mono part).mono_right (vecEnd E)).symm, ?_⟩⟩))).trans
    (h.cells (112#64, 4, 4294967295#64) (by simp [EvalCall.cells]))
  intro r mem
  obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
  exact (gap z own).spots

/-- A filled temporary block with a finished header becomes the top. -/
theorem Stage.publish (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows (scriptBlocks b c ++ temp))
    (some : rows.length < cap) (keep : Changes (pushRanges E out rows os) m heap)
    (gap : ∀ o ∈ os, ∀ z ∈ coreSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616)
    (cond : readLE heap (E.sp + 112#64) 4 = 4294967295#64)
    (first : readLE heap (nextPlace out rows) 8 = b)
    (end_ : readLE heap (nextPlace out rows + 8#64) 8 = b + word bytes.length)
    (stop : readLE heap (nextPlace out rows + 16#64) 8 = b + word c)
    (exact_ : c = bytes.length) (null : c = 0 ↔ b = 0) (short : bytes.length ≤ 520)
    (data : ShaReply.argument m b (word bytes.length) = bytes)
    (top : readLE heap (E.vec + 8#64) 8 = nextPlace out rows + 24#64) :
    Stage H S base start E mine k heap n old room last out cap (rows ++ [⟨b, c, bytes⟩])
      temp := by
  have whole : ShaReply.argument heap b (word bytes.length) = bytes := by
    refine Eq.trans ?_ data
    by_cases none : c = 0
    · have : bytes.length = 0 := exact_ ▸ none
      simp [this, ShaReply.argument, word]
    have mem : (b, c) ∈ scriptBlocks b c := by simp [blocks_some none]
    have away := h.tempAway (List.mem_append_left _ mem)
    refine keep.argument ?_
    rw [Counts.value (by omega), ← exact_]
    refine Clear.apart (r := (b, c)) (List.forall_mem_cons.mpr
      ⟨(nextPlace_apart h some).2 _ (by simp [mem]), List.forall_mem_cons.mpr
        ⟨(away.mono_right ((vecEnd E).trans fixed.inside)).symm, fun r mem => ?_⟩⟩)
    exact (away.mono_right ((E.slots fit r mem).trans fixed.frame.inside)).symm
  refine Stage.push (row := ⟨b, c, bytes⟩) fixed h some keep gap fit cond
    ⟨first, end_, stop, exact_.ge, by dsimp only; omega, null, whole⟩ ?_ short
  rw [top, nextPlace, BitVec.add_assoc]
  exact congrArg (out + ·) (Counts.add (24 * rows.length) 24)

end BtcLean.Impl.ISA.X86.Interpreter
