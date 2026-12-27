import BtcLean.Impl.ISA.RV64.CoreEvalFullMove
import BtcLean.Impl.ISA.RV64.CoreEvalInserted
import BtcLean.Impl.ISA.RV64.CoreEvalPushRoom

/-!
  # A push onto a full stack as an insertion at its end on RV64

  Checked claims:
  * `fullCode`: the push function has all parts of an insertion at the end.
  * `Loaded.pushCall`: a call with a vector of a handler puts a copy of the
    vector on top of the stack. It does not matter whether there was room
    for its header. At most two requests for storage are used.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m m0 heap : Memory} {cell sp old out vec item t back slot guard ptr array a : Word}
  {E : EvalCall} {mine : List (Word × Nat)} {k k' n n' len room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare} {g r : Nat → Word}
  {u : State} {post : State → Prop}

/-- The words that the push function saves, seen from its own stack pointer. -/
def fullSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(8#64, guard), (24#64, g 25), (32#64, g 24), (40#64, g 23), (48#64, g 22), (56#64, g 21),
    (64#64, g 20), (72#64, g 19), (80#64, g 18), (88#64, g 9), (96#64, g 8), (104#64, back)]

/-- They are the words that the epilogue reads. -/
private theorem full_saved : Slots m (sp - 112#64) (fullSaved g guard back) ↔
    Slots m sp (pushSaved g guard back) := by
  have at_ : sp - 112#64 = sp + 18446744073709551504#64 := by rw [BitVec.sub_eq_add_neg]; rfl
  simp only [at_, Slots, fullSaved, pushSaved, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, BitVec.add_assoc, BitVec.reduceAdd]

/-- The facts about the memory that the code needs. -/
def FullReady (p : Permissions) (E : EvalCall) (cell guard : Word) (m : Memory) : Prop :=
  StackHelpers p m ∧ readLE m spanAt 8 = spanThird ∧
    GuardSeen p m (E.sp - BitVec.ofNat 64 65776) 67520 cell guard

/-- The addresses and registers of the push function. -/
def fullPlan (out vec cell item guard back : Word) (g : Nat → Word) (n len : Nat) :
    InsertPlan where
  outerBack := coreRV64StackPushBase + 460
  itemBack := coreRV64StackPushBase + 288
  filled := coreRV64StackPushBase + 332
  freed := coreRV64StackPushBase + 426
  outerRegs := fullOuter g out vec cell item n
  itemRegs := fullInner g out vec cell item n len
  filledRegs := fullFilled g out vec cell item n len
  freedRegs := fullFreed g out vec cell item n len
  vals := fullSaved g guard back

/-- The code stores the new header of the stack. -/
private theorem fullStore (helpers : StackHelpers p m)
    (kept : ∀ j ∈ saved, r j = fullFreed g out vec cell item n len array a j)
    (write : Span p.writable vec 24) (even : vec.toNat % 8 = 0) :
    CheckedArrives p ⟨coreRV64StackPushBase + 426, r, m⟩ (fun t =>
      t.pc = coreRV64StackPushBase + 144 ∧ (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n)) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  obtain ⟨w0, w8, w16⟩ := rowFields write even
  rw [saved_all] at kept
  simp only [fullFreed, fullFilled, fullInner, fullOuter, put_apply, Nat.reduceEqDiff,
    ↓reduceIte] at kept
  obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  rv_steps 4 linked ex w8 [r8, r9, r19, r21, tripled, BitVec.add_comm (word (24 * grown n)) array]
    144
  refine ⟨_, .refl, rfl, by simp [saved, put_apply], by rv_fields, ?_, ?_, ?_⟩ <;>
    rv_norm [r20]

/-- The push function has all parts of an insertion at the end. -/
theorem fullCode (fixed : EvalFixed p H lib S base start cell E) (small : n ≤ 4000256)
    (short : len ≤ 520) (even : back.toNat % 2 = 0) (top : g 2 = E.sp) :
    InsertCode p (FullReady p E cell (readLE base cell 8))
      (fullPlan out E.vec cell item (readLE base cell 8) back g n len) cell (E.sp - 112#64) E.vec
      out item ptr (readLE base cell 8) back g n n len where
  request := fun ready top kept block write even access evenItem first last =>
    fullItem ready.1 top kept block write even access evenItem first last short
  copy := fun ready top kept block write even access evenItem first last pos from_ into =>
    fullPlace ready.1 top kept block write even access evenItem first last pos short from_ into
  move := fun code top kept evenA evenO evenV fill read apart null access gap stop =>
    fullMove (fun heap keep => ⟨(code heap keep).1, (code heap keep).2.1⟩) fixed.span.read top kept
      small evenA evenO evenV fill read apart null access gap stop
  leave := by
    intro m r array a ready topR kept saves canary write evenV apart
    obtain ⟨t, path, pc, kept1, keep, first, last, stop⟩ :=
      fullStore ready.1 kept write evenV
    have at_ : E.sp - 112#64 = E.sp + 18446744073709551504#64 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    have other (q : Word × Nat) (gap : Apart S q) : readLE t.mem q.1 q.2 = readLE m q.1 q.2 :=
      keep.read (Clear.apart (r := q) (List.forall_mem_singleton.mpr (gap.mono fixed.inside)))
    have seen : GuardSeen p t.mem (E.sp - BitVec.ofNat 64 65776) 67520 cell (readLE base cell 8) :=
      { ready.2.2 with
        slot := (other (guardSlot, 8) fixed.ses.slotAway).trans ready.2.2.slot
        value := (other (cell, 8) fixed.ses.away).trans ready.2.2.value }
    have saves1 : Slots t.mem (E.sp - 112#64) (fullSaved g (readLE base cell 8) back) := by
      refine saves.changes keep (lo := 8#64) (n := 104) (Clear.apart (r := (_, 104))
        (List.forall_mem_singleton.mpr (apart.mono (growRange_slot _ _ (by decide))).symm)) ?_
      simp [fullSaved]
    have helpers1 : StackHelpers p t.mem := fun k =>
      ⟨path.mapped (ready.1 k).1 (ready.1 k).2.2, (ready.1 k).2⟩
    rw [saved_all] at kept
    simp only [fullPlan, fullFreed, fullFilled, fullInner, fullOuter, put_apply, Nat.reduceEqDiff,
      ↓reduceIte] at kept
    have same (j : Nat) (mem : j ∈ 2 :: saved) := kept1 j mem
    obtain ⟨tpc, tr, tm⟩ := t
    dsimp only at *
    subst pc
    obtain ⟨w, path2, pcW, memW, keptW⟩ := helperLeave (r := tr) (g := g) (sp := E.sp)
      (vec := E.vec) (place := array + word (24 * (n + 1))) (item := a + word len) helpers1
      (fixed.frame.room fixed.ses) seen (by
        obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
        simp only [Regs, pushLive, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true]
        refine ⟨(same 2 (by simp)).trans (topR.trans at_), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          refine (same _ (by simp [saved])).trans ?_ <;> assumption) even
      (full_saved.mp saves1) top
    refine ⟨w, path.trans path2, ⟨pcW, ?_, fun j mem => keptW j (List.mem_cons_of_mem _ mem)⟩, ?_⟩
    · rw [keptW 2 (by simp), top]
      exact (BitVec.sub_add_cancel _ _).symm
    · rw [memW]
      exact ⟨keep, first, last, stop⟩
  even := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [fullPlan] <;> decide
  fits := by simp [fullPlan, fullSaved]

/-- The code reaches the first request of a push onto a full stack. -/
private theorem fullEnter (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap rows vs [])
    (call : Calling E.sp g m0 coreRV64StackPushBase back u)
    (dst : u.regs 10 = E.vec) (src : u.regs 11 = item)
    (full : rows.length = cap) (few : rows.length ≤ 4000256) :
    CheckedArrives p u (fun t =>
      Calling (E.sp - 112#64) (fullOuter u.regs out E.vec cell item rows.length) t.mem
        (HeapService.new).base (coreRV64StackPushBase + 460) t ∧
      t.regs 10 = word (24 * grown rows.length) ∧
      Changes [insertFrame (E.sp - 112#64)] u.mem t.mem ∧
      Slots t.mem (E.sp - 112#64) (fullSaved u.regs (readLE base cell 8) back)) := by
  have at_ : E.sp - 112#64 = E.sp + 18446744073709551504#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have read : Span p.readable E.vec 24 := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨z, path, pc, keep, saves, hold, x10, x11, rest⟩ := pushSpill (r := u.regs)
    (helpers.work fixed.ses h.stage.work) (fixed.frame.room fixed.ses)
    (fixed.frame.seen fixed.ses h.stage.work) call.top dst src call.link read fixed.vecEven
    fixed.apart.reads h.stage.stack.last h.stage.stack.stop
  rw [← call.pc] at path
  replace pc := pc.trans (ite_eq_left (by rw [full]))
  have h1 := h.stage.changes (os := pushSlots) fixed keep (by decide) (by decide)
  obtain ⟨y, path2, callY, x10Y⟩ := fullAsk (r := z.regs) (helpers.work fixed.ses h1.work) hold
    ⟨rest 24 (by simp), rest 25 (by simp)⟩ x10 read fixed.vecEven h1.stack.first few
    (fixed.third.now h1.work) fixed.third.read (fixed.most.now h1.work) fixed.most.read
  rw [← pc] at path2
  have mem := callY.mem
  refine ⟨y, path.trans path2, ?_, x10Y, ?_, ?_⟩
  · rw [at_, mem]
    exact callY
  · rw [mem]
    refine keep.parts (List.forall_mem_map.mpr fun o own => ⟨_, List.mem_singleton_self _, ?_⟩)
    have : ∀ o ∈ pushSlots, (o.1 - 18446744073709551512#64).toNat + o.2 ≤ 104 := by decide
    have part := Part.at_ (s := insertFrame (E.sp - 112#64)) (o.1 - 18446744073709551512#64) o.2
      (this o own)
    have eq : (insertFrame (E.sp - 112#64)).1 + (o.1 - 18446744073709551512#64) = E.sp + o.1 := by
      simp only [insertFrame]
      bv_omega
    rwa [eq] at part
  · rw [mem]
    exact full_saved.mpr saves

/-- A call puts a copy of one of the vectors on top of the stack. -/
theorem Loaded.pushCall (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1 + growth rows.length cap) u.mem n old room last out cap
      rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520) (few : rows.length ≤ 4000256)
    (call : Calling E.sp g m0 coreRV64StackPushBase back u) (even : back.toNat % 2 = 0)
    (dst : u.regs 10 = E.vec) (src : u.regs 11 = E.sp + slot)
    (next : ∀ v out' cap' a, CallSite E.sp g back v →
      Loaded H S base start E mine k v.mem n old room last out' cap'
        (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] → Served p lib post v) :
    Served p lib post u := by
  by_cases some : rows.length < cap
  · exact (h.less (k := k + 1) (by omega)).pushRoom helpers fixed mem short some call even dst src
      fun v a site rest => next v out cap a site rest
  have full : rows.length = cap := by have := h.stage.stack.fits; omega
  rw [growth_full full.ge] at h
  refine h.insert fixed mem short (Code := FullReady p E cell (readLE base cell 8))
    (fun work => ⟨helpers.work fixed.ses work, fixed.span.now work,
      fixed.frame.seen fixed.ses work⟩)
    (fullCode fixed few short even call.top) full few le_rfl
    (fullEnter helpers fixed h call dst src full few) fun v out' cap' a site rest =>
      next v out' cap' a ⟨site.pc, site.top, fun j own => (site.kept j own).trans
        (call.kept j own)⟩ (insertRow_end ▸ rest)

end BtcLean.Impl.ISA.RV64.CoreEval
