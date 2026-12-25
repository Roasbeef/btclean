import BtcLean.Impl.ISA.X86.InterpreterMoveCall
import BtcLean.Impl.ISA.X86.InterpreterNumberEndCode

/-!
  # A larger block for the bytes of a script number on x86-64

  The two places that append a byte to a full block call the same three
  library functions in the same order. One theorem follows the storage
  through both.

  Checked claims:
  * The new block holds the old bytes and the new one.
  * The old block is released, and the state of EvalScript is kept.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out d b1 b2 b3 : Word} {E : EvalCall}
  {mine temp temp' sl : List (Word × Nat)} {k n len room cap : Nat} {last digits : List UInt8}
  {rows : List StackRow} {q : Nat → Word} {u : State} {post : State → Prop} {byte : UInt8}
  {vals : List (Word × Word)} {z : Word × Nat} {Q : Word → State → Prop}

/-- The order of the temporary blocks does not matter. -/
theorem Stage.reorder (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (order : temp.Perm temp') :
    Stage H S base start E mine k m n old room last out cap rows temp' := by
  have all : (stageBlocks old room out cap rows temp).Perm
      (stageBlocks old room out cap rows temp') :=
    List.Perm.append_left _ (List.Perm.append_left _ order)
  obtain ⟨news, trail, own⟩ := h.trail
  exact { h with
    work := h.work.perm (all.append_right mine)
    trail := ⟨news, trail, fun b mem => own b (all.mem_iff.mpr mem)⟩ }

/-- The function is mapped at every point of a handler's work. -/
theorem Numeric.writer (numeric : Numeric p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) : NumberLinked p m :=
  ⟨(numeric.work fixed.ses h.work).1, numeric.serializeRun⟩

/-- The slots of the function are below the stack pointer and hold neither
state nor the listed words. -/
structure Scratch (sl : List (Word × Nat)) (vals : List (Word × Word)) : Prop where
  /-- The slots are low. -/
  low : ∀ o ∈ sl, Lower o ∧ (o.1 + 65760#64).toNat + o.2 ≤ 67616
  /-- They hold no state. -/
  gap : ∀ o ∈ sl, ∀ y ∈ stageSlots, SlotsApart o y
  /-- The library functions do not change them. -/
  spill : ∀ o ∈ sl, SlotsApart (lowSlot 18446744073709551488#64) o
  /-- The listed words are low. -/
  words : ∀ v ∈ vals, Lower (v.1, 8) ∧ (v.1 + 65760#64).toNat + 8 ≤ 67616
  /-- They are elsewhere. -/
  apart : ∀ v ∈ vals, ∀ o ∈ lowSlot 18446744073709551488#64 :: sl, SlotsApart o (v.1, 8)

/-- What holds between two calls. -/
structure CallKept (E : EvalCall) (z : Word × Nat) (vals : List (Word × Word)) (m heap : Memory) :
    Prop where
  /-- The listed words. -/
  words : Slots heap E.sp vals
  /-- The frame of EvalScript. -/
  frame : UpperKept E z m heap

/-- A step in low slots and outside the frame. -/
theorem Stage.callKept {rs : List (Word × Nat)} {heap m0 : Memory} (s : Scratch sl vals)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) (up : Upper z)
    (b : CallKept E z vals m0 m) (keep : H.Keeps rs m heap)
    (each : ∀ r ∈ rs, Apart r S ∨
      ∃ o ∈ lowSlot 18446744073709551488#64 :: sl, r = (E.sp + o.1, o.2)) :
    CallKept E z vals m0 heap := by
  refine ⟨h.savedKept fixed b.words keep up s.words fun r mem => ?_,
    b.frame.trans (h.upperKept fixed keep fun r mem => ?_)⟩
  · rcases each r mem with away | ⟨o, own, eq⟩
    · exact .inl away
    · exact .inr (.inr ⟨o, eq, .inr fun v mem' => s.apart v mem' o own⟩)
  · rcases each r mem with away | ⟨o, own, eq⟩
    · exact .inl away
    · refine .inr (.inr ⟨o, eq, .inr ?_⟩)
      rcases List.mem_cons.mp own with rfl | own
      · decide
      · exact (s.low o own).1

/-- The library functions keep the slots of the function. -/
theorem Stage.spills {rs : List (Word × Nat)} {heap : Memory} (s : Scratch sl vals)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (keep : H.Keeps rs m heap) (each : ∀ r ∈ rs, Apart r S ∨
      r = (E.sp + (lowSlot 18446744073709551488#64).1, (lowSlot 18446744073709551488#64).2)) :
    Spills sl E.sp m heap := fun o mem =>
  h.slotRead (z := o) fixed keep (s.low o mem).2 fun r mem' => (each r mem').imp_right fun eq =>
    .inr ⟨_, eq, s.spill o mem⟩

/-- A byte is appended to a full block. -/
theorem Stage.growByte (s : Scratch sl vals) (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows
      (scriptBlocks d len ++ temp)) (up : Upper z) {m0 heap : Memory}
    (b : CallKept E z vals m0 u.mem) (data : ShaReply.argument u.mem d (word len) = digits)
    (size : digits.length = len) (limit : len ≤ 4)
    (call : Calling (E.sp + 18446744073709551488#64) fs q heap (HeapService.new).base b1 u)
    (df : u.directionFlag = false) (user : b1.toNat < 2 ^ 47 ∧ b2.toNat < 2 ^ 47 ∧
      b3.toNat < 2 ^ 47) (count : u.regs 7 = word (grown len))
    (code : GrowthCode p fs E.sp d len byte sl q u.mem b1 b2 b3 Q)
    (next : ∀ new t, Q new t → t.directionFlag = false → new ≠ 0 → CallKept E z vals m0 t.mem →
      ShaReply.argument t.mem new (word (len + 1)) = digits ++ [byte] →
      Stage H S base start E mine k t.mem n old room last out cap rows
        (scriptBlocks new (grown len) ++ temp) → Served p lib post t) : Served p lib post u := by
  have big : len < grown len ∧ grown len ≤ 8 := by unfold grown; omega
  have fits := fun o mem => (s.low o mem).2
  have lows {r : Word × Nat} (mem : r ∈ spots E.sp sl) :
      ∃ o ∈ lowSlot 18446744073709551488#64 :: sl, r = (E.sp + o.1, o.2) := by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact ⟨o, List.mem_cons_of_mem _ own, rfl⟩
  refine h.createIn (d := 18446744073709551488#64) (by decide) fixed call df user.1 count
    (by omega) (by unfold heapLimit; omega) fun w site nonnull keepW stage2 => ?_
  have b2' := h.callKept s fixed up b keepW fun r mem =>
    .inr ⟨_, List.mem_cons_self, List.mem_singleton.mp mem⟩
  have spill := h.spills s fixed keepW fun r mem => .inr (List.mem_singleton.mp mem)
  have linked := numeric.writer fixed stage2
  obtain ⟨new, at_⟩ : ∃ x, x = w.regs 0 := ⟨_, rfl⟩
  have own : (new, grown len) ∈ (new, grown len) :: (scriptBlocks d len ++ temp) :=
    List.mem_cons_self
  rw [← at_] at stage2 nonnull
  have newS : Apart (new, grown len) S := stage2.tempAway own
  have pointAt : Part (new + word len, 1) (new, grown len) := by
    refine Part.at_ (s := (new, grown len)) (word len) 1 ?_
    rw [Counts.value (by omega)]
    dsimp only
    omega
  have listed {b : Word × Nat} (mem : b ∈ (new, grown len) :: (scriptBlocks d len ++ temp)) :
      b ∈ stageBlocks old room out cap rows
        ((new, grown len) :: (scriptBlocks d len ++ temp)) ++ mine :=
    List.mem_append_left _ (by simp only [stageBlocks, List.mem_append]; exact .inr (.inr mem))
  have write : UserSpan p.writable (new + word len) 1 :=
    fixed.ses.writable stage2.work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ (listed own), pointAt⟩
      (by dsimp only; omega)
  have frameS : Part (E.sp - BitVec.ofNat 64 65760, 67616) S := fixed.frame.inside
  have awayFrame : Apart (E.sp - BitVec.ofNat 64 65760, 67616) (new + word len, 1) :=
    ((newS.mono pointAt).mono_right frameS).symm
  -- the old block
  have older {r : Word × Nat} (mem : r ∈ scriptBlocks d len) :
      Apart (new, grown len) r ∧ Apart r S := by
    have pairs := (List.pairwise_append.mp stage2.work.apart).1
    have tail := (List.pairwise_append.mp (List.pairwise_append.mp pairs).2.1).2.1
    exact ⟨(List.pairwise_cons.mp tail).1 r (List.mem_append_left _ mem),
      stage2.tempAway (List.mem_cons_of_mem _ (List.mem_append_left _ mem))⟩
  have inFrame {o : Word × Nat} (mem : o ∈ lowSlot 18446744073709551488#64 :: sl) :
      Part (E.sp + o.1, o.2) S := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact fixed.frame.slot _ _ (by decide)
    · exact fixed.frame.slot _ _ (fits o mem)
  have data2 := h.tempData (a := d) (c := len) (bytes := digits)
    (fun b mem => List.mem_append_left _ mem) size.le (by omega) keepW (fun r mem b mem' => by
      obtain rfl := List.mem_singleton.mp mem
      exact ((h.tempAway (List.mem_append_left _ mem')).mono_right
        (inFrame List.mem_cons_self)).symm) (size.symm ▸ data)
  -- the new byte
  obtain ⟨-, t, path, keep, stored, rest⟩ := code w site spill linked (at_ ▸ write)
    (at_ ▸ awayFrame)
  rw [← at_] at keep stored rest
  have wide : Changes ((new, grown len) :: spots E.sp sl) w.mem t.mem := keep.parts
    (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, pointAt⟩,
      fun r mem => ⟨r, List.mem_cons_of_mem _ mem, .refl⟩⟩)
  have stage3 := stage2.fill (os := sl) fixed wide s.gap fits
  have keepT : H.Keeps ((new, grown len) :: spots E.sp sl) w.mem t.mem := .changes wide
    (List.forall_mem_cons.mpr ⟨stage2.tempOwned own, fun r mem => by
      obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact stage2.work.owned ⟨S, List.mem_cons_self, inFrame (List.mem_cons_of_mem _ own)⟩⟩)
  have b3' := stage2.callKept s fixed up b2' keepT
    (List.forall_mem_cons.mpr ⟨.inl newS, fun r mem => .inr (lows mem)⟩)
  have df2 := path.direction.trans site.direction
  refine .code path ?_
  by_cases zero : len = 0
  · rw [ite_eq_left zero] at rest
    obtain rfl : digits = [] := List.length_eq_zero_iff.mp (size.trans zero)
    subst zero
    refine next new t rest df2 nonnull b3' ?_ (by
      rw [blocks_some (by omega)]
      simpa [scriptBlocks] using stage3)
    exact slice_snoc (m := t.mem) (by decide) (by simp [ShaReply.argument, word])
      (fun _ _ => rfl) stored
  rw [ite_eq_right zero] at rest
  obtain ⟨heap2, q2, call2, dst, src, amount, rest⟩ := rest
  have oldBlock : (d, len) ∈ scriptBlocks d len := by simp [blocks_some zero]
  have oldTemp : (d, len) ∈ (new, grown len) :: (scriptBlocks d len ++ temp) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ oldBlock)
  have data3 := stage2.tempData (a := d) (c := len) (bytes := digits)
    (fun b mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem)) size.le (by omega) keepT
    (List.forall_mem_cons.mpr ⟨fun b mem => (older mem).1, fun r mem b mem' => by
      obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact ((older mem').2.mono_right (inFrame (List.mem_cons_of_mem _ own))).symm⟩) data2
  rw [size] at data3
  have readOld : UserSpan p.readable d len := fixed.ses.readable stage2.work (r := (d, len))
    ⟨_, List.mem_cons_of_mem _ (listed oldTemp), .refl⟩ (by dsimp only; omega)
  refine stage3.copyIn (d := 18446744073709551488#64) (by decide) fixed call2 df2 user.2.1
    (by omega) big.1.le dst src amount readOld (older oldBlock).2.symm fun v site2 v0 keepV dataV
      stage4 => ?_
  have headPart : Part (new, len) (new, grown len) := Part.head big.1.le
  have eachV : ∀ r ∈ (new, len) :: spots E.sp [lowSlot 18446744073709551488#64], Apart r S ∨
      r = (E.sp + (lowSlot 18446744073709551488#64).1, (lowSlot 18446744073709551488#64).2) :=
    List.forall_mem_cons.mpr ⟨.inl (newS.mono headPart), fun r mem =>
      .inr (List.mem_singleton.mp mem)⟩
  have keepV' : H.Keeps ((new, len) :: spots E.sp [lowSlot 18446744073709551488#64]) t.mem v.mem :=
    .changes keepV (List.forall_mem_cons.mpr
      ⟨(stage3.tempOwned own).head _ big.1.le, List.forall_mem_singleton.mpr
        (stage3.work.owned ⟨S, List.mem_cons_self, inFrame List.mem_cons_self⟩)⟩)
  have b4 := stage3.callKept s fixed up b3' keepV' fun r mem =>
    (eachV r mem).imp_right fun eq => ⟨_, List.mem_cons_self, eq⟩
  have behind : Apart (new + word len, 1) (new, len) :=
    Apart.behind (word len) (by rw [Counts.value (by omega)]) (by
      rw [Counts.value (by omega)]
      omega)
  have storedV : v.mem (new + word len) = byte.toBitVec := by
    refine Eq.trans ?_ stored
    have := keepV.byte (a := new + word len) (n := 1) (i := 0) (Clear.apart
      (r := (new + word len, 1)) (List.forall_mem_cons.mpr ⟨behind.symm,
        List.forall_mem_singleton.mpr (((newS.mono pointAt).mono_right
          (inFrame List.mem_cons_self)).symm)⟩)) (by decide)
    simpa [word] using this
  have all : ShaReply.argument v.mem new (word (digits ++ [byte]).length) = digits ++ [byte] := by
    rw [List.length_append, List.length_singleton, size]
    exact slice_snoc (m := v.mem) (by omega) (dataV.trans data3) (fun _ _ => rfl) storedV
  -- the old block is released
  obtain ⟨-, t2, path2, heap3, q3, keep2, call3, dst3, amount3, rest⟩ := rest v site2
    v0 (stage3.spills s fixed keepV' eachV) (numeric.writer fixed stage4)
  have stage5 := stage4.changes fixed keep2 s.gap fits
  have owned4 : ∀ r ∈ spots E.sp sl, H.Owned v.mem r.1 r.2 := fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact stage4.work.owned ⟨S, List.mem_cons_self, inFrame (List.mem_cons_of_mem _ own)⟩
  have b5 := stage4.callKept s fixed up b4 (.changes keep2 owned4) fun r mem => .inr (lows mem)
  have stage5' := stage5.reorder (temp' := (d, len) :: (new, grown len) :: temp) (by
    rw [blocks_some zero]
    exact List.Perm.swap _ _ _)
  refine .code path2 (stage5'.destroyIn (d := 18446744073709551488#64) (by decide) fixed call3
    (path2.direction.trans site2.direction) user.2.2 dst3 amount3 (by omega)
    fun x site3 keepX stage6 => ?_)
  have eachX : ∀ r ∈ (d, len) :: spots E.sp [lowSlot 18446744073709551488#64], Apart r S ∨
      r = (E.sp + (lowSlot 18446744073709551488#64).1, (lowSlot 18446744073709551488#64).2) :=
    List.forall_mem_cons.mpr ⟨.inl (older oldBlock).2, fun r mem =>
      .inr (List.mem_singleton.mp mem)⟩
  have b6 := stage5.callKept s fixed up b5 keepX fun r mem =>
    (eachX r mem).imp_right fun eq => ⟨_, List.mem_cons_self, eq⟩
  obtain ⟨-, t3, path3, keep3, done⟩ := rest x site3 (stage5.spills s fixed keepX eachX)
    (numeric.writer fixed stage6)
  have stage7 := stage6.changes fixed keep3 s.gap fits
  have owned6 : ∀ r ∈ spots E.sp sl, H.Owned x.mem r.1 r.2 := fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact stage6.work.owned ⟨S, List.mem_cons_self, inFrame (List.mem_cons_of_mem _ own)⟩
  have b7 := stage6.callKept s fixed up b6 (.changes keep3 owned6) fun r mem => .inr (lows mem)
  -- the contents of the new block stay
  have only : scriptBlocks new (grown len) = [(new, grown len)] := blocks_some (by omega)
  have fitsAll : (digits ++ [byte]).length ≤ grown len := by
    rw [List.length_append, List.length_singleton, size]
    omega
  have missed {o : Word × Nat} (mem : o ∈ lowSlot 18446744073709551488#64 :: sl) :
      ∀ b ∈ scriptBlocks new (grown len), Apart (E.sp + o.1, o.2) b := by
    rw [only]
    exact List.forall_mem_singleton.mpr (newS.mono_right (inFrame mem)).symm
  have missedAll : ∀ r ∈ spots E.sp sl, ∀ b ∈ scriptBlocks new (grown len), Apart r b := by
    intro r mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact missed (List.mem_cons_of_mem _ own)
  have inTemp {more : List (Word × Nat)} :
      ∀ b ∈ scriptBlocks new (grown len), b ∈ (new, grown len) :: more := by
    rw [only]
    exact List.forall_mem_singleton.mpr List.mem_cons_self
  have data5 := stage4.tempData inTemp fitsAll (by omega) (.changes keep2 owned4) missedAll all
  have data6 := stage5.tempData inTemp fitsAll (by omega) keepX (List.forall_mem_cons.mpr
    ⟨by rw [only]; exact List.forall_mem_singleton.mpr (older oldBlock).1.symm,
      List.forall_mem_singleton.mpr (missed List.mem_cons_self)⟩) data5
  have data7 := stage6.tempData inTemp fitsAll (by omega) (.changes keep3 owned6) missedAll data6
  rw [List.length_append, List.length_singleton, size] at data7
  exact .code path3 (next new t3 done (path3.direction.trans site3.direction) nonnull b7 data7
    (only ▸ stage7))

end BtcLean.Impl.ISA.X86.Interpreter
