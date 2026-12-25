import BtcLean.Impl.ISA.ChangesSplit
import BtcLean.Impl.ISA.RV64.CoreEvalAnswerItem
import BtcLean.Impl.ISA.RV64.CoreEvalHelperPop
import BtcLean.Impl.ISA.RV64.CoreEvalHelperPush

/-!
  # Calls to the stack helpers on RV64

  A handler pushes an answer by a call. Its own temporary blocks may stay in
  use.

  Checked claims:
  * `Stage.pushCall`: after the call the stack of the interpreter has one
    element more.
  * No call changes a slot of the frame above the stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script.Interpreter (encodeBool)
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out back o b item ptr : Word} {E : EvalCall}
  {mine temp os rs : List (Word × Nat)} {k n i j room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g r : Nat → Word} {u : State} {post : State → Prop}
  {vals : List (Nat × Word)} {bit : Bool}

/-- The part of the stack that the helpers and the storage functions use. -/
def helperSlots : List (Word × Nat) :=
  [(18446744073709547520#64, 4096), (18446744073709551576#64, 8), (18446744073709551592#64, 24),
    (18446744073709551512#64, 8), (18446744073709551528#64, 88), (18446744073709547408#64, 4096),
    (18446744073709551576#64, 40)]

/-- A slot of the frame that no helper changes. -/
def Above (o : Word) (i : Nat) : Prop :=
  (o + 65776#64).toNat + i ≤ 67520 ∧ ∀ z ∈ helperSlots, SlotsApart z (o, i)

instance (o : Word) (i : Nat) : Decidable (Above o i) := inferInstanceAs (Decidable (_ ∧ _))

/-- The helpers keep these slots. -/
def Upper (E : EvalCall) (m heap : Memory) : Prop :=
  ∀ o i, Above o i → readLE heap (E.sp + o) i = readLE m (E.sp + o) i

/-- Changes to the listed slots do not reach it. -/
theorem Above.clear (h : Above o i) (sub : ∀ z ∈ os, z ∈ helperSlots) :
    Clear (spots E.sp os) (E.sp + o) i :=
  Clear.apart (r := (E.sp + o, i)) (List.forall_mem_map.mpr fun z mem => (h.2 z (sub z mem)).spots)

/-- The removal of an element keeps these slots. -/
theorem Untouched.upper (h : Untouched E helperPopSlots temp m heap) : Upper E m heap :=
  fun o i above => h.1 o i ⟨above.1, fun z mem => above.2 z
    ((by decide : ∀ z ∈ (18446744073709547520#64, 4096) :: helperPopSlots, z ∈ helperSlots)
      z mem)⟩

/-- The push gets its block from a call further down the stack. -/
private theorem Stage.createBelow (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (call : Calling (E.sp + 18446744073709551504#64) g m (HeapService.new).base back u)
    (even : back.toNat % 2 = 0) (count : u.regs 10 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite (E.sp + 18446744073709551504#64) g back v → v.regs 10 ≠ 0 →
      H.Keeps (spots E.sp [(18446744073709547408#64, 4096)]) u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 10, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have inner : StackFrame S 4096 112 (E.sp + 18446744073709551504#64) :=
    fixed.frame.callee (inner := E.sp + 18446744073709551504#64) (taken := 112) (low := 4096)
      (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm) (by decide) (by decide) (by decide)
  have range : [callRange (E.sp + 18446744073709551504#64)] =
      spots E.sp [(18446744073709547408#64, 4096)] := by
    simp only [callRange, spots, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd]
  have scratch : ∃ r ∈ E.ranges, Part (callRange (E.sp + 18446744073709551504#64)) r := by
    refine ⟨E.range, List.mem_cons_self, ?_⟩
    rw [callRange, BitVec.add_assoc]
    exact E.slot _ _ (by decide)
  refine createGranted fixed.ses inner (by decide) call even h.work trail scratch count pos limit
    fun v site effect work trail => next v site effect.nonzero (range ▸ effect.keeps) ?_
  have keep := effect.keeps
  rw [range] at keep
  have away := h.away (fixed.frame.slot 18446744073709547408#64 4096 (by decide))
  refine h.after fixed keep (spots_apart (by decide))
    (List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ (by decide))))
    (List.forall_mem_singleton.mpr away.1)
    (List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem))
    (work.perm ?_) ⟨_, trail, fun b mem => ?_⟩
  · have := List.perm_middle (a := (v.regs 10, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out cap rows) (l₂ := temp ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this.symm
  · simp only [stageBlocks, List.mem_append, List.mem_cons] at mem own ⊢
    rcases mem with mem | mem | mem | mem
    · exact .inr (own b (.inl mem))
    · exact .inr (own b (.inr (.inl mem)))
    · exact .inl mem
    · exact .inr (own b (.inr (.inr mem)))

/-- A slot of the frame is unchanged if every changed range misses it. -/
private theorem frameKept (keep : Changes rs m heap) (gap : ∀ q ∈ rs, Apart q (E.sp + o, i)) :
    readLE heap (E.sp + o) i = readLE m (E.sp + o) i :=
  keep.read (Clear.apart (r := (E.sp + o, i)) gap)

/-- The saved words lie in the frame of the function. -/
private theorem savedFit (g : Nat → Word) (a c : Word) : ∀ v ∈ pushSaved g a c,
    (v.1 + 65776#64).toNat + 8 ≤ 67520 ∧ SlotsApart (18446744073709547408#64, 4096) (v.1, 8) := by
  simp only [pushSaved, List.forall_mem_cons]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, List.forall_mem_nil _⟩

/-- From the new block to the return. -/
private theorem Stage.pushFill (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows
      (scriptBlocks b bytes.length ++ temp))
    (static : StaticVector p H S base item ptr bytes) (levelItem : item.toNat % 8 = 0)
    (some : rows.length < cap) (short : bytes.length ≤ 1) (null : bytes.length = 0 ↔ b = 0)
    (hold : Regs (pushLive g E.sp (nextPlace out rows) E.vec cell item) r) (block : r 15 = b)
    (count : r 19 = word bytes.length) (even : back.toNat % 2 = 0) (top : g 2 = E.sp)
    (saves : Slots m E.sp (pushSaved g (readLE base cell 8) back))
    (next : ∀ v, v.pc = back → (∀ j ∈ 2 :: saved, v.regs j = g j) → Upper E m v.mem →
      Stage H S base start E mine k v.mem n old room last out cap
        (rows ++ [⟨b, bytes.length, bytes⟩]) temp → Served p lib post v) :
    Served p lib post ⟨coreRV64StackPushBase + 92, r, m⟩ := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have own := List.mem_append_left mine mem
  have now := static.now h.work
  have fresh {q : Word × Nat} (from_ : H.Owned base q.1 q.2) {z : Word × Nat}
      (into : z ∈ stageBlocks old room out cap rows (scriptBlocks b bytes.length ++ temp) ++ mine) :
      Apart z q := fun x hit other =>
    h.work.fresh z into x hit (Heap.Owned.hit (r := q) from_ other)
  have endPart := (vecEnd E).trans fixed.inside
  have single (one : bytes.length = 1) : (b, 1) ∈ scriptBlocks b bytes.length ++ temp :=
    List.mem_append_left _ (by simp [scriptBlocks, one])
  have single' (one : bytes.length = 1) :
      (b, 1) ∈ stageBlocks old room out cap rows (scriptBlocks b bytes.length ++ temp) ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (single one)))
  obtain ⟨t, path, keep, first, end_, stop, last_, copied, hold2, pc⟩ := helperStore (b := b)
    (helpers.work fixed.ses h.work) hold block count short
    (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩)
    (span_part fixed.ses.write fixed.inside fixed.ses.gap) fixed.vecEven h.stack.last
    (fixed.ses.writable h.work (r := (nextPlace out rows, 24))
      ⟨_, List.mem_cons_of_mem _ own, part⟩)
    (place_even h.even rows) static.read levelItem now.first now.last
    (outer.mono_right fixed.inside) ((fresh (q := (item, 24)) static.owned own).mono part)
    fun one => by
      have away := h.tempAway (single one)
      refine ⟨⟨Nat.mod_one _, one ▸ static.readBytes⟩, ⟨Nat.mod_one _, fixed.ses.writable h.work
        (r := (b, 1)) ⟨_, List.mem_cons_of_mem _ (single' one), .refl⟩⟩,
        away.mono_right fixed.inside, (others _ (List.mem_append_right _ (List.mem_append_right _
          (single one)))).symm, ?_⟩
      have := (fresh (q := (ptr, bytes.length)) static.ownedBytes own).mono part
      rwa [one] at this
  refine .code path ?_
  obtain ⟨mid, keep1, keep2, equal⟩ := keep.split
  have above {o : Word} {i : Nat} (fit : (o + 65776#64).toNat + i ≤ 67520) :
      readLE t.mem (E.sp + o) i = readLE m (E.sp + o) i := by
    have inS : Part (E.sp + o, i) S := fixed.frame.slot o i fit
    refine frameKept keep (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
      ⟨outer.mono_right inS, List.forall_mem_singleton.mpr
        ((fixed.apart.mono (E.slot o i fit)).mono_right (vecEnd E)).symm⟩⟩)
    by_cases none : bytes.length = 0
    · exact fun x hit => absurd hit (by simp [Hits, none])
    · obtain one : bytes.length = 1 := by omega
      exact one ▸ (h.tempAway (single one)).mono_right inS
  have done (data : ShaReply.argument mid b (word bytes.length) = bytes)
      (h2 : Stage H S base start E mine k mid n old room last out cap rows
        (scriptBlocks b bytes.length ++ temp)) :
      Stage H S base start E mine k t.mem n old room last out cap
        (rows ++ [⟨b, bytes.length, bytes⟩]) temp :=
    h2.publish (os := []) fixed some keep2 (by simp) (by simp) first end_ stop rfl null
      (by omega) data last_
  have stage : Stage H S base start E mine k t.mem n old room last out cap
      (rows ++ [⟨b, bytes.length, bytes⟩]) temp := by
    by_cases none : bytes.length = 0
    · have same : mid = m := funext fun x => keep1 x (outside_iff.mpr
        (List.forall_mem_singleton.mpr (by simp [Hits, none])))
      exact done (by simp [ShaReply.argument, word, List.length_eq_zero_iff.mp none]) (same ▸ h)
    · obtain one : bytes.length = 1 := by omega
      have h' := h
      rw [blocks_some none] at h'
      have h2 := h'.fill (os := []) fixed keep1 (by simp) (by simp)
      refine done ?_ (by rw [blocks_some none]; exact h2)
      have data := now.data
      rw [one, slice_one] at data ⊢
      rw [← data, equal b (by simp [Hits, one]), copied one]
  obtain ⟨tpc, tr, tm⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨w, path2, pc2, mem2, kept2⟩ := helperLeave (helpers.work fixed.ses stage.work)
    (fixed.frame.room fixed.ses) (fixed.frame.seen fixed.ses stage.work) hold2 even
    (fun v mem => (above (savedFit _ _ _ v mem).1).trans (saves v mem)) top
  exact .code path2 (next w pc2 kept2 (mem2 ▸ fun o i up => above up.1) (mem2 ▸ stage))

/-- An answer is pushed by a call. -/
theorem Stage.pushCall (helpers : StackHelpers p base) (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (some : rows.length < cap) (pc : u.pc = coreRV64StackPushBase) (link : u.regs 1 = back)
    (even : back.toNat % 2 = 0) (at_ : u.regs 10 = E.vec) (from_ : u.regs 11 = answerAt bit)
    (hold : EvalHold E u.regs) (regs : Regs vals u.regs) (held : ∀ v ∈ vals, v.1 ∈ saved)
    (next : ∀ v b, v.pc = back → EvalHold E v.regs → Regs vals v.regs → Upper E u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap
        (rows ++ [⟨b, (encodeBool bit).length, encodeBool bit⟩]) temp → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨ptr, static⟩ := answers bit
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have own := List.mem_append_left mine mem
  have now := static.now h.work
  have top : r 2 = E.sp := hold.all.1
  have short : (encodeBool bit).length ≤ 1 := by cases bit <;> decide
  have room' : Room p 65776 1744 0 E.sp := fixed.frame.room fixed.ses
  obtain ⟨t, path, heap, keep, saves, keep2, hold2, rest⟩ := helperEnter (len :=
    (encodeBool bit).length) (helpers.work fixed.ses h.work) room'
    (fixed.frame.seen fixed.ses h.work) top at_ from_ link
    (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven fixed.apart.reads
    h.stack.last h.stack.stop (nextPlace_ne h some)
    (fixed.ses.writable h.work (r := (nextPlace out rows, 24))
      ⟨_, List.mem_cons_of_mem _ own, part⟩)
    (place_even h.even rows) static.read (answer_even bit)
    (static.away.mono fixed.frame.inside).reads now.first now.last short
  have h1 := h.changes fixed keep (by decide) (by decide)
  have h2 := h1.placed (os := []) fixed some keep2 (by simp) (by simp)
  have upper1 : Upper E m0 t.mem := fun o i up =>
    (frameKept keep2 (List.forall_mem_singleton.mpr (outer.mono_right
      (fixed.frame.slot o i up.1)))).trans (keep.read (up.clear (by decide)))
  have saves2 : Slots t.mem E.sp (pushSaved r (readLE base cell 8) back) := fun v mem =>
    (frameKept keep2 (List.forall_mem_singleton.mpr (outer.mono_right
      (fixed.frame.slot v.1 8 (savedFit _ _ _ v mem).1)))).trans (saves v mem)
  have finish {m1 : Memory} {b : Word} (up : Upper E m0 m1) : ∀ v, v.pc = back →
      (∀ j ∈ 2 :: saved, v.regs j = r j) → Upper E m1 v.mem →
      Stage H S base start E mine k v.mem n old room last out cap
        (rows ++ [⟨b, (encodeBool bit).length, encodeBool bit⟩]) temp → Served p lib post v :=
    fun v pc kept up' stage => next v b pc
      (hold.keep fun j mem => kept j ((by decide : ∀ j ∈ evalKept, j ∈ 2 :: saved) j mem))
      (fun w mem => (kept w.1 (List.mem_cons_of_mem _ (held w mem))).trans (regs w mem))
      (fun o i above => (up' o i above).trans (up o i above)) stage
  refine .code path ?_
  obtain ⟨tpc, tr, tm⟩ := t
  dsimp only at *
  by_cases none : (encodeBool bit).length = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨rfl, r15, r19⟩ := rest
    exact Stage.pushFill (b := 0) helpers fixed (by
      rw [show scriptBlocks 0 (encodeBool bit).length = [] from ite_eq_left none]
      exact h2.fewer) static
      (answer_even bit) some short (by simp [none]) hold2 r15 (by rw [r19, none]; rfl) even top
      saves2 (finish upper1)
  · rw [ite_eq_right none] at rest
    obtain ⟨rfl, r1, r10, r19⟩ := rest
    obtain ⟨a2, a3, a4, a8, a9, a18, a22, a26, a27⟩ := pushLive_all hold2
    refine Stage.createBelow (g := tr) fixed h2 ⟨rfl, rfl, r1, a2, fun _ _ => rfl⟩ (by decide) r10
      (by omega) (by unfold heapLimit; omega) fun v site nonnull keepV h3 => ?_
    have up3 {o : Word} {i : Nat} (fit : (o + 65776#64).toNat + i ≤ 67520)
        (far : SlotsApart (18446744073709547408#64, 4096) (o, i)) :
        readLE v.mem (E.sp + o) i = readLE tm (E.sp + o) i :=
      keepV.read (h2.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self,
        fixed.frame.slot o i fit⟩) (Clear.apart (r := (E.sp + o, i))
          (List.forall_mem_singleton.mpr far.spots))
    obtain ⟨-, path3, rfl⟩ := helperTaken (r := v.regs) (helpers.work fixed.ses h3.work)
    rw [← site.pc] at path3
    refine .code path3 ?_
    have hold3 : Regs (pushLive r E.sp (nextPlace out rows) E.vec cell (answerAt bit))
        (put v.regs 15 (v.regs 10)) := by
      obtain ⟨k3, k4, k8, k9, k18, -, -, -, k22, -, -, -, k26, k27⟩ := saved_all.mp site.kept
      simp [Regs, pushLive, put_apply, site.top, nextPlace, *]
    exact Stage.pushFill (b := v.regs 10) helpers fixed (by rw [blocks_some none]; exact h3) static
      (answer_even bit) some short ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩ hold3
      (by simp [put_apply]) (by simp [put_apply, site.kept 19 (by decide), r19]) even top
      (fun w mem => (up3 (savedFit _ _ _ w mem).1 (savedFit _ _ _ w mem).2).trans (saves2 w mem))
      (finish fun o i up => (up3 up.1 (up.2 _ (by decide))).trans (upper1 o i up))

end BtcLean.Impl.ISA.RV64.CoreEval
