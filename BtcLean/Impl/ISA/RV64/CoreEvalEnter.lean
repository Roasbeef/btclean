import BtcLean.Impl.ISA.RV64.CoreEvalAround
import BtcLean.Impl.ISA.RV64.CoreEvalBetween
import BtcLean.Impl.ISA.RV64.CoreEvalEnterCode
import BtcLean.Impl.ISA.RV64.CoreEvalEnterLocals
import BtcLean.Impl.ISA.RV64.CoreEvalEnterScript
import BtcLean.Impl.ISA.RV64.CoreEvalEntry

/-!
  # The entry of EvalScript leads to the loop on RV64

  This joins the parts of the prologue. After it the loop state holds with
  an empty payload, no counted opcode and the caller's script stack.

  Checked claims:
  * `EvalEntry.stores`: every call stores its arguments and finds its script.
  * `EvalEntry.opens`: a script that is not too long reaches the test for an
    empty script.
  * `EvalEntry.reaches`: a call with a nonempty script reaches the top of the
    loop with the first state of the reference.
  * The prologue changes only its frame, the status and the execution data.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend (separatorByte)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ConditionStack ExecState)
open BtcLean.Secp256k1 (Point)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell exec out a : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k cap : Nat} {rows : List StackRow} {u : State} {post : State → Prop}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {xs ys : List (Word × Nat × Word)} {os : List (Word × Nat)} {weight : Int}

/-- What the prologue may change. -/
def entryRanges (E : EvalCall) (exec : Word) : List (Word × Nat) :=
  (E.err, 4) :: (exec, 40) :: spots E.sp [(0#64, 1744)]

/-- Two lists of variables. -/
theorem Cells.append (h : Cells m a xs) (k : Cells m a ys) : Cells m a (xs ++ ys) :=
  fun v mem => (List.mem_append.mp mem).elim (h v) (k v)

/-- Slots of the frame are among the ranges of the prologue. -/
theorem entryParts (fit : ∀ o ∈ os, o.1.toNat + o.2 ≤ 1744) :
    ∀ r ∈ spots E.sp os, ∃ q ∈ entryRanges E exec, Part r q := by
  intro r mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact ⟨(E.sp + 0#64, 1744), by simp [entryRanges, spots],
    Part.offsets (by simpa using fit o own)⟩

/-- These ranges lie on the shared stack. -/
theorem EvalEntry.ranges (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (fixed : EvalCaller p H lib S base m cell E) : ∀ r ∈ entryRanges E exec, Part r S := by
  simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fixed.errInside, entry.execInside,
    (E.slot 0#64 1744 (by decide)).trans fixed.frame.inside⟩

/-- The prologue keeps the script stack and the storage. -/
theorem EvalEntry.holds (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (fixed : EvalCaller p H lib S base u.mem cell E)
    (keep : Changes (entryRanges E exec) u.mem heap) :
    StackVector heap E.vec out cap rows ∧
      HeapWork H S base heap (stackBlocks out cap rows ++ mine) k ∧
      HeapTrail H E.ranges u.mem heap (stackBlocks out cap rows) := by
  have frame : Part (E.sp + 0#64, 1744) E.range := E.slot 0#64 1744 (by decide)
  have insideS := entry.ranges fixed
  have owned : ∀ r ∈ entryRanges E exec, H.Owned u.mem r.1 r.2 := fun r mem =>
    entry.work.owned ⟨S, List.mem_cons_self, insideS r mem⟩
  have away (r : Word × Nat) (mem : r ∈ entryRanges E exec) (b : Word × Nat)
      (own : b ∈ stackBlocks out cap rows) : Apart r b :=
    ((entry.work.away b (List.mem_append_left _ own)).mono_right (insideS r mem)).symm
  have vec : ∀ r ∈ entryRanges E exec, Apart r (E.vec, 24) := by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fixed.errVec.symm, entry.execVec, fixed.apart.mono frame⟩
  refine ⟨entry.stack.after (.changes keep owned)
      (entry.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩)
      (fun b mem => Heap.block_owned (entry.work.live b (List.mem_append_left _ mem))) vec
      (fun r mem => entry.stack.apartFront (away r mem))
      (fun r mem b own => away r mem b (List.mem_append_right _ own)),
    entry.work.changes keep fun r mem => ⟨S, List.mem_cons_self, insideS r mem⟩, ?_⟩
  have trail := HeapTrail.start (H := H) (rs := E.ranges) (m := u.mem) |>.changes keep owned (by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨_, by simp [EvalCall.ranges], .refl⟩, ⟨(exec, 40), by
      simp [EvalCall.ranges, entry.blocks _ List.mem_cons_self], .refl⟩,
      ⟨E.range, by simp [EvalCall.ranges], frame⟩⟩)
  simpa using trail.listed (more := stackBlocks out cap rows) fun b mem => by
    simp [EvalCall.ranges, entry.blocks b (List.mem_cons_of_mem _ mem)]

/-- The script object is not changed in the frame. -/
private theorem objectKept {script data : Word} {n : Nat} {rs : List (Word × Nat)}
    (h : Core.Storage m script data n) (keep : Changes rs m heap)
    (clear : ∀ r ∈ rs, Apart r (script, 32)) : Core.Storage heap script data n := by
  have gap : Clear rs script 32 := Clear.apart (r := (script, 32)) clear
  have size := keep.read (gap.field 28 4 (by decide))
  have first := keep.read (a := script) (n := 8) (by simpa using gap.field 0 8 (by decide))
  unfold Core.Storage at h ⊢
  rw [show script + 28 = script + BitVec.ofNat 64 28 from rfl, size, first]
  exact h

/-- What the prologue sets before it tests for an empty script. -/
def openCells (E : EvalCall) (r : Nat → Word) : List (Word × Nat × Word) :=
  (openedCells r E.guard ++ [(48#64, 8, E.data)]) ++ scriptCells E.data

/-- The registers at the test for an empty script. -/
def Opened (E : EvalCall) (r : Nat → Word) : Prop :=
  r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧ r 9 = E.vec ∧ r 18 = E.script ∧ r 19 = E.err ∧
    r 21 = E.version ∧ r 22 = E.version ∧ r 27 = E.data + word E.code.length

/-- The prologue stores all arguments and finds the script. -/
theorem EvalEntry.stores (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (fixed : EvalCaller p H lib S base u.mem cell E)
    (services : Services p H lib S base encode pair)
    (next : ∀ (t : State) (size : Nat), t.pc = evalEntry + 284 → Opened E t.regs →
      t.regs 15 = word size → size < 2 ^ 31 → (size ≤ 10029 ↔ E.code.length ≤ 10000) →
      Changes (entryRanges E exec) u.mem t.mem →
      Cells t.mem E.sp (openedCells u.regs E.guard ++ [(48#64, 8, E.data)]) →
      Served p lib post t) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have work (heap : Memory) (keep : Changes (entryRanges E exec) u.mem heap) :=
    (entry.holds fixed keep).2.1
  have code (heap : Memory) (keep : Changes (entryRanges E exec) u.mem heap) : Linked p heap :=
    fixed.linked.work fixed.ses (work heap keep)
  have seen := fixed.frame.seen fixed.ses entry.work
  rw [fixed.guard] at seen
  have linked := fixed.linked.work fixed.ses entry.work
  have version : u.regs 14 = 0 ∨ u.regs 14 = 1 := entry.versionArg ▸ entry.old
  -- one question for a static vector
  have ask (t : State) {g back : Word} (guard : g ∈ staticGuards)
      (keep : Changes (entryRanges E exec) u.mem t.mem) (pc : t.pc = coreRV64GuardAcquireBase)
      (link : t.regs 1 = back) (even : back.toNat % 2 = 0) (at_ : t.regs 10 = g)
      (next : ∀ v, v.pc = back → v.regs 10 = 0 → (∀ j ∈ 2 :: CoreSha.saved, v.regs j = t.regs j) →
        v.mem = t.mem → Served p lib post v) : Served p lib post t :=
    askGuard services.guards (code _ keep) pc link even at_
      ((services.statics g guard).now (work _ keep)) (services.statics g guard).read.2 next
  -- the question for the next one
  have again (t : State) {from_ g back : Word}
      (place : (from_, back, g) ∈ [(evalEntry + 102, evalEntry + 122, coreRV64OneGuard),
        (evalEntry + 122, evalEntry + 142, coreRV64FalseGuard),
        (evalEntry + 142, evalEntry + 232, coreRV64TrueGuard)])
      (guard : g ∈ staticGuards) (even : back.toNat % 2 = 0)
      (keep : Changes (entryRanges E exec) u.mem t.mem) (pc : t.pc = from_) (zero : t.regs 10 = 0)
      (next : ∀ v, v.pc = back → v.regs 10 = 0 → (∀ j ∈ 2 :: CoreSha.saved, v.regs j = t.regs j) →
        v.mem = t.mem → Served p lib post v) : Served p lib post t := by
    obtain ⟨pcT, r, m⟩ := t
    dsimp only at *
    subst pc
    obtain ⟨v, path, pcV, link, at_, kept, same⟩ := enterNext (code _ keep) zero place
    exact .code path (ask v guard (same.symm ▸ keep) pcV link even at_ fun w pcW zeroW keptW memW =>
      next w pcW zeroW (fun j mem => (keptW j mem).trans (kept j mem)) (memW.trans same))
  have pcU := entry.pc
  have top := entry.top
  obtain ⟨t1, path1, pc1, link1, at1, r2, r3, r4, r9, r18, r19, keep1, cells1⟩ :=
    enterSave linked room top seen version
  rw [← pcU] at path1
  have total1 := keep1.parts (entryParts (E := E) (exec := exec) (by decide))
  refine .code path1 (ask t1 (by simp [staticGuards]) total1 pc1 link1 (by decide) at1
    fun v1 pcV1 zero1 kept1 mem1 => ?_)
  refine again v1 (.head _) (by simp [staticGuards]) (by decide) (mem1.symm ▸ total1) pcV1 zero1
    fun v2 pcV2 zero2 kept2 mem2 => ?_
  replace mem2 := mem2.trans mem1
  refine again v2 (.tail _ (.head _)) (by simp [staticGuards]) (by decide) (mem2.symm ▸ total1) pcV2
    zero2 fun v3 pcV3 zero3 kept3 mem3 => ?_
  replace mem3 := mem3.trans mem2
  refine again v3 (.tail _ (.tail _ (.head _))) (by simp [staticGuards]) (by decide)
    (mem3.symm ▸ total1) pcV3 zero3 fun v4 pcV4 zero4 kept4 mem4 => ?_
  replace mem4 := mem4.trans mem3
  have kept (j : Nat) (mem : j ∈ 2 :: CoreSha.saved) : v4.regs j = t1.regs j :=
    (kept4 j mem).trans ((kept3 j mem).trans ((kept2 j mem).trans (kept1 j mem)))
  replace r2 := (kept 2 (by simp)).trans r2
  replace r3 := (kept 3 (by simp [CoreSha.saved])).trans r3
  replace r4 := (kept 4 (by simp [CoreSha.saved])).trans r4
  replace r9 := (kept 9 (by simp [CoreSha.saved])).trans r9
  replace r18 := (kept 18 (by simp [CoreSha.saved])).trans r18
  replace r19 := (kept 19 (by simp [CoreSha.saved])).trans r19
  rw [← mem4] at total1 cells1
  -- the script
  have hit (o : Word) (i : Nat) (v : Word) {xs : List (Word × Nat × Word)} {heap : Memory}
      (cells : Cells heap E.sp xs) (mem : (o, i, v) ∈ xs) : readLE heap (E.sp + o) i = v :=
    cells _ mem
  have clear : ∀ r ∈ entryRanges E exec, Apart r (E.script, 32) := by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fixed.objectClear _ (by simp [EvalCall.ranges]),
      fixed.objectClear _ (by simp [EvalCall.ranges, entry.blocks _ List.mem_cons_self]),
      (fixed.objectClear E.range (by simp [EvalCall.ranges])).mono (E.slot 0#64 1744 (by decide))⟩
  obtain ⟨pcT, r, m⟩ := v4
  dsimp only at *
  subst pcV4
  obtain ⟨t5, path5, pc5, kept5, r21, r22, r27, ⟨size, bound, limit, r15⟩, same5⟩ :=
    enterScript (code _ total1) room r2 zero4
      (hit 188#64 4 _ cells1 (by simp [openedCells])) version (r18.trans entry.scriptArg)
      fixed.objectRead fixed.objectEven (objectKept fixed.object total1 clear) fixed.fits
  have keep5 : Changes (spots E.sp [(48#64, 8)]) m t5.mem := by
    rw [same5]
    exact storeLE_changes.mono (by simp [spots])
  have total5 := total1.trans (keep5.parts (entryParts (E := E) (exec := exec) (by decide)))
  have cells5 : Cells t5.mem E.sp (openedCells u.regs E.guard ++ [(48#64, 8, E.data)]) :=
    Cells.append (cells1.changes keep5 (spots_apart (by
      simp only [openedCells, cellSlots, List.map_cons, List.map_nil]
      decide))) (List.forall_mem_singleton.mpr (by rw [same5, X86.StackReads.eight]))
  have same (j : Nat) (mem : j ∈ enterKept) : t5.regs j = r j := kept5 j mem
  have g3 := entry.saved 3 (by simp [CoreSha.saved])
  have g4 := entry.saved 4 (by simp [CoreSha.saved])
  exact .code path5 (next t5 size pc5
    ⟨(same 2 (by simp [enterKept])).trans r2, (same 3 (by simp [enterKept])).trans (r3.trans g3),
      (same 4 (by simp [enterKept])).trans (r4.trans g4),
      (same 9 (by simp [enterKept])).trans (r9.trans entry.vecArg),
      (same 18 (by simp [enterKept])).trans (r18.trans entry.scriptArg),
      (same 19 (by simp [enterKept])).trans (r19.trans entry.errArg),
      r21.trans entry.versionArg, r22.trans entry.versionArg, r27⟩ r15 bound limit total5 cells5)

/-- The status and the execution data are among the ranges of the prologue. -/
theorem statusParts : ∀ r ∈ (E.err, 4) :: (exec, 40) :: spots E.sp scriptSlots,
    ∃ q ∈ entryRanges E exec, Part r q :=
  List.forall_mem_cons.mpr ⟨⟨_, by simp [entryRanges], .refl⟩, List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩, entryParts (by decide)⟩⟩

/-- These stores do not touch the arguments. -/
theorem EvalEntry.statusAway (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (fixed : EvalCaller p H lib S base m cell E) {r : Nat → Word} :
    ∀ a ∈ (E.err, 4) :: (exec, 40) :: spots E.sp scriptSlots,
      ∀ q ∈ spots E.sp (cellSlots (openedCells r E.guard ++ [(48#64, 8, E.data)])),
        Apart a q := by
  have fit : ∀ o ∈ cellSlots (openedCells r E.guard ++ [(48#64, 8, E.data)]),
      (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by
    simp only [openedCells, cellSlots, List.map_append, List.map_cons, List.map_nil]
    decide
  refine List.forall_mem_cons.mpr
    ⟨fun q mem => (fixed.errApart.mono (E.slots fit q mem)).symm, List.forall_mem_cons.mpr
      ⟨fun q mem => (entry.execApart.mono (E.slots fit q mem)).symm, spots_apart ?_⟩⟩
  simp only [openedCells, cellSlots, List.map_append, List.map_cons, List.map_nil]
  decide

/-- The prologue sets all variables for a script that is not too long. -/
theorem EvalEntry.opens (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base u.mem cell E) (services : Services p H lib S base encode pair)
    (next : ∀ t, t.pc = evalEntry + 1122 → Opened E t.regs → t.regs 15 = E.data →
      Changes (entryRanges E exec) u.mem t.mem → Cells t.mem E.sp (openCells E u.regs) →
      Served p lib post t) : Served p lib post u := by
  refine entry.stores fixed.toEvalCaller services
    fun t size pc regs r15 _ limit total cells => ?_
  have hit (o : Word) (i : Nat) (v : Word) (mem : (o, i, v) ∈
      openedCells u.regs E.guard ++ [(48#64, 8, E.data)]) : readLE t.mem (E.sp + o) i = v :=
    cells _ mem
  have linked := fixed.linked.work fixed.ses (entry.holds fixed.toEvalCaller total).2.1
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r27⟩ := regs
  obtain ⟨pcT, r, m⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨t6, path6, pc6, kept6, data6, keep6, cells6⟩ :=
    enterStatus linked (fixed.frame.room fixed.ses) r2 r19 fixed.errSome r22 entry.old r15
      (limit.mpr fixed.small) (hit 48#64 8 E.data (by simp))
      (hit 80#64 8 exec (by simp [openedCells, entry.execArg]))
      (hit 56#64 8 E.flags (by simp [openedCells, entry.flagsArg])) entry.plain
      ⟨fixed.errEven, span_part fixed.ses.write fixed.errInside fixed.ses.gap⟩
      (span_part fixed.ses.write entry.execInside fixed.ses.gap) entry.execEven
      fixed.errApart.symm.reads entry.execApart.symm.reads
  exact .code path6 (next t6 pc6
    ⟨(kept6 2 (by simp)).trans r2, (kept6 3 (by simp)).trans r3, (kept6 4 (by simp)).trans r4,
      (kept6 9 (by simp)).trans r9, (kept6 18 (by simp)).trans r18, (kept6 19 (by simp)).trans r19,
      (kept6 21 (by simp)).trans r21, (kept6 22 (by simp)).trans r22,
      (kept6 27 (by simp)).trans r27⟩ data6 (total.trans (keep6.parts statusParts))
    (Cells.append (cells.changes keep6 (entry.statusAway fixed.toEvalCaller)) cells6))

/-- The blocks after the prologue. There is no payload and no alternative
stack. -/
def entryLayout (out : Word) (cap : Nat) (rows : List StackRow) : Layout :=
  ⟨0, 0, [], out, cap, rows, 0, 0, []⟩

/-- The loop state after the prologue is the first state of the reference. -/
private theorem EvalEntry.between (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base u.mem cell E)
    (keep : Changes (entryRanges E exec) u.mem heap)
    (cells : Cells heap E.sp (openCells E u.regs ++ localCells E.sp)) :
    Between H S base u.mem E mine k heap (.initial (stackItems rows) weight)
      (entryLayout out cap rows) := by
  have hit (o : Word) (i : Nat) (v : Word) (mem : (o, i, v) ∈ openCells E u.regs ++
      localCells E.sp) : readLE heap (E.sp + o) i = v := cells _ mem
  obtain ⟨stack, work, trail⟩ := entry.holds fixed.toEvalCaller keep
  refine ⟨⟨?_, hit 72#64 8 0 (by simp [localCells]),
    .none (hit _ _ _ (by simp [openCells, scriptCells])) ?_ ?_, stack, entry.even, entry.short,
    by simpa [stageBlocks, scriptBlocks, stackBlocks, rowBlocks, Layout.altBlocks, entryLayout]
      using work,
    ⟨_, trail, by simp [stageBlocks, scriptBlocks, entryLayout]⟩⟩,
    ⟨?_, ?_, ?_, le_rfl, Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun i lt => absurd lt (Nat.not_lt_zero _)⟩, rfl,
    by simp [entryLayout], ⟨_, trail, by
      simp [stageBlocks, scriptBlocks, stackBlocks, rowBlocks, Layout.altBlocks, Layout.blocks,
        entryLayout]⟩, rfl, rfl, Nat.zero_le _⟩
  · have saves := entry.saved
    simp only [CoreSha.saved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true] at saves
    obtain ⟨-, -, g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27⟩ := saves
    simp only [Cells, EvalCall.cells, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals exact hit _ _ _ (by
      simp [openCells, openedCells, scriptCells, localCells, entry.checkerArg,
        entry.versionArg, entry.flagsArg, entry.execArg, entry.execAt, entry.link,
        EvalCall.during, EvalCall.codeStart, EvalCall.depth, entryLayout,
        ExecState.initial, separatorByte, ConditionStack.ofList_nil, ConditionStack.initial, word,
        g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, entry.cursor])
  · rw [BitVec.add_assoc]
    exact hit 320#64 8 0 (by simp [openCells, scriptCells])
  · rw [BitVec.add_assoc]
    exact hit 328#64 8 0 (by simp [openCells, scriptCells])
  · exact hit 336#64 8 0 (by simp [openCells, scriptCells])
  · rw [BitVec.add_assoc]
    exact hit 344#64 8 0 (by simp [openCells, scriptCells])
  · rw [BitVec.add_assoc]
    exact hit 352#64 8 0 (by simp [openCells, scriptCells])

/-- The prologue leads to the top of the loop with the first state of the
reference. -/
theorem EvalEntry.reaches (entry : EvalEntry p H S base E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base u.mem cell E) (services : Services p H lib S base encode pair)
    (nonempty : E.code ≠ [])
    (next : ∀ t, EvalSite (E.during (.initial (stackItems rows) weight)
        (entryLayout out cap rows)) (evalEntry + 372) t →
      Between H S base u.mem E mine k t.mem (.initial (stackItems rows) weight)
        (entryLayout out cap rows) → Served p lib post t) : Served p lib post u := by
  refine entry.opens fixed services fun t pc regs r15 total cells => ?_
  have before : E.data.toNat < (E.data + word E.code.length).toNat := by
    have small := fixed.small
    have bound := fixed.ses.ends fixed.read
    have pos : 0 < E.code.length := List.length_pos_iff.mpr nonempty
    rw [BitVec.toNat_add, X86.Counts.value (n := E.code.length) (by omega)]
    omega
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r27⟩ := regs
  obtain ⟨pcT, r, m⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨t1, path, pc1, kept, r23, r24, keep, more⟩ := enterLocals
    (fixed.linked.work fixed.ses (entry.holds fixed.toEvalCaller total).2.1)
    (fixed.frame.room fixed.ses) r2 r15 r27 before
  replace total := total.trans (keep.parts (entryParts (E := E) (exec := exec) (by decide)))
  replace cells := Cells.append (cells.changes keep (spots_apart (by
    simp only [openCells, openedCells, scriptCells, cellSlots, List.map_append, List.map_cons,
      List.map_nil]
    decide))) more
  refine .code path (next t1 ⟨pc1, ?_⟩ (entry.between fixed total cells))
  simp only [EvalHold, EvalCall.live, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  exact ⟨(kept 2 (by simp)).trans r2, (kept 3 (by simp)).trans r3, (kept 4 (by simp)).trans r4,
    (kept 9 (by simp)).trans r9, (kept 18 (by simp)).trans r18, (kept 19 (by simp)).trans r19,
    (kept 21 (by simp)).trans r21, (kept 22 (by simp)).trans r22, r23, r24,
    (kept 27 (by simp)).trans r27⟩

end BtcLean.Impl.ISA.RV64.CoreEval
