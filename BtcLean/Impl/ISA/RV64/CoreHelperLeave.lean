import BtcLean.Impl.ISA.RV64.CoreHelperBody
import BtcLean.Impl.ISA.RV64.CoreHelperMemory
import BtcLean.Impl.ISA.RV64.CoreStorage

/-!
  # The checker call and the end of RV64 EvalChecksig

  The helper asks the checker object, stores its answer, frees its copy of
  the script code, checks the stack guard and returns to its caller.

  Checked claims:
  * The call target is the first entry of the method table.
  * The helper returns one after either answer, because the policy rule for
    null signatures is never active.
  * The caller's registers are restored and the storage is given back.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {data table target guard : Word} {mine : List (Word × Nat)} {k cap n : Nat}
  {E : HelperCall} {r : Nat → Word} {u : State} {post : State → Prop} {code : List UInt8}

/-- The arguments of the checker call. -/
theorem askChecker (linked : Linked p m) (hold : HelperHold E r) (pass : r 10 = 1)
    (first : readLE m E.checker 8 = table) (entry : readLE m table 8 = target)
    (read : DataAccess p.readable E.checker 8) (read2 : DataAccess p.readable table 8)
    (even : target.toNat % 2 = 0) :
    CheckedArrives p ⟨helperEntry + 508, r, m⟩ (fun t => ∃ q,
      Calling E.sp q m target (helperEntry + 530) t ∧ HelperHold E q ∧ q 24 = 1 ∧
      t.regs 10 = E.checker ∧ t.regs 11 = E.sig ∧ t.regs 12 = E.key ∧
      t.regs 13 = E.sp + 56#64 ∧ t.regs 14 = versionWord E.version) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, r8, r9, r18, r19, -, r21, r22, r23⟩ := hold.all
  rv_block linked
  rv_norm [pass, show (1#64 == 0#64) = false from rfl]
  rv_block linked
  rv_norm [top, r8, r18, r19, r23, first, entry]
  refine ⟨read, read2, _, .refl, _, ⟨even_link even, rfl, rfl, top, fun _ _ => rfl⟩,
    hold.keep ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [helperKept, put_apply]

/-- Core's rule for null signatures is off in a consensus flag word. -/
private theorem policy (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags >>> 14 &&& 1#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- The answer is stored. The helper itself succeeds. -/
theorem takeAnswer (linked : Linked p m) (hold : HelperHold E r) (spare : r 24 = 1)
    (write : DataAccess p.writable E.out 1) {ok : Bool} (bit : r 10 = if ok then 1 else 0) :
    CheckedArrives p ⟨helperEntry + 530, r, m⟩ (fun t => t.pc = helperEntry + 432 ∧
      (∀ w ∈ E.live, w.1 ≠ 8 → t.regs w.1 = w.2) ∧ t.regs 8 = 1 ∧
      t.mem = storeLE 1 m E.out (r 10)) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, r8, r9, r18, r19, -, r21, r22, r23⟩ := hold.all
  rv_block linked
  rv_norm [r22]
  refine store_next linked ex write fun linked => ?_
  rv_block linked 432
  have keep {f : Nat → Word} (same : f 2 = r 2 ∧ f 3 = r 3 ∧ f 4 = r 4 ∧ f 9 = r 9 ∧
      f 18 = r 18 ∧ f 19 = r 19 ∧ f 20 = r 20 ∧ f 21 = r 21 ∧ f 22 = r 22 ∧ f 23 = r 23) :
      ∀ w ∈ E.live, w.1 ≠ 8 → f w.1 = w.2 := by
    have all := hold.all
    simp only [HelperCall.live, List.forall_mem_cons]
    simp [same, all]
  have test : (r 10 != 0) = ok := by rw [bit]; cases ok <;> rfl
  rw [test]
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
    rv_block linked 432
    rv_norm [r9, policy, spare]
    exact ⟨_, .refl, rfl, keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨_, .refl, rfl, keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, bit, rfl⟩

/-- The script code is freed if it has a block. -/
theorem leaveDrop (linked : Linked p m) (room : Room p 65536 240 0 E.sp) (top : r 2 = E.sp)
    (field : readLE m (E.sp + 84#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 30) (ptr : cap ≠ 0 → readLE m (E.sp + 56#64) 8 = data) :
    CheckedArrives p ⟨helperEntry + 432, r, m⟩ (fun t => t.mem = m ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      if cap = 0 then t.pc = helperEntry + 440
      else t.pc = HeapService.free.base ∧ t.regs 1 = helperEntry + 634 ∧ t.regs 10 = data) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have sign := X86.Counts.signed (n := n) (by omega)
    have value : (word n).toNat = n := X86.Counts.value (by omega)
    rv_steps 1 linked ex room [top, field, sign, value, short] 440
    simp only [show decide (28 < n) = false by simpa using short, Bool.false_eq_true, ↓reduceIte,
      none]
    exact ⟨_, .refl, rfl, by simp [saved, put_apply], rfl⟩
  · rw [sizeField, ite_eq_right none] at field
    have sign := X86.Counts.signed (n := n + 29) (by omega)
    have value : (word (n + 29)).toNat = n + 29 := X86.Counts.value (by omega)
    have wide : decide (28 < n + 29) = true := by simp
    rv_steps 2 linked ex room [top, field, sign, value, wide, ptr none] 440
    simp only [ite_eq_right none]
    exact ⟨_, .refl, rfl, by simp [saved, put_apply], by dsimp only; decide, rfl, rfl⟩

/-- After the release the helper goes on to its epilogue. -/
theorem leaveBack (linked : Linked p m) :
    CheckedArrives p ⟨helperEntry + 634, r, m⟩ (fun t => t.pc = helperEntry + 440 ∧
      t.regs = r ∧ t.mem = m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  rv_block linked 440
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- The epilogue checks the guard and restores the caller's registers. -/
theorem leaveFrame (linked : Linked p m) (room : Room p 65536 240 0 E.sp) (top : r 2 = E.sp)
    (gp : r 3 = E.g 3) (tp : r 4 = E.g 4) (r20 : r 20 = E.cell)
    (tls : DataAccess p.readable E.cell 8) (canary : readLE m E.cell 8 = guard)
    (saves : Slots m E.sp (helperSaved E.g guard E.back)) (even : E.back.toNat % 2 = 0) :
    CheckedArrives p ⟨helperEntry + 440, r, m⟩ (fun t =>
      CallSite (E.sp + 240#64) E.g E.back t ∧ t.mem = m ∧ t.regs 10 = r 8) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Slots, helperSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saves
  obtain ⟨s120, s136, s144, s152, s160, s168, s176, s184, s192, s200, s208, s216, s224, s232, -⟩ :=
    saves
  rv_steps 2 linked ex room [top, r20, s120, canary, s136, s144, s152, s160, s168, s176, s184,
    s192, s200, s208, s216, s224, s232]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, gp, tp]⟩, rfl, rfl⟩

/-- From the chosen result to the caller. -/
theorem leaveHelper (ses : Session p H lib S base E.cell) (frame : StackFrame S 65536 240 E.sp)
    (h : HelperMemory H S base mine k E data cap code u.mem) (pc : u.pc = helperEntry + 432)
    (hold : ∀ w ∈ E.live, w.1 ≠ 8 → u.regs w.1 = w.2) (even : E.back.toNat % 2 = 0)
    (small : code.length < 2 ^ 30) (next : ∀ v,
      CallSite (E.sp + 240#64) E.g E.back v → v.regs 10 = u.regs 8 →
      HeapWork H S base v.mem mine k → Served p lib post v) : Served p lib post u := by
  have room := frame.room ses
  obtain ⟨top, gp, tp, r20⟩ : u.regs 2 = E.sp ∧ u.regs 3 = E.g 3 ∧ u.regs 4 = E.g 4 ∧
      u.regs 20 = E.cell := by
    simp only [HelperCall.live, List.forall_mem_cons] at hold
    exact ⟨hold.1 (by decide), hold.2.1 (by decide), hold.2.2.1 (by decide),
      hold.2.2.2.2.2.2.2.1 (by decide)⟩
  have finish {v : State} (pc : v.pc = helperEntry + 440)
      (same : ∀ j ∈ 2 :: saved, v.regs j = u.regs j)
      (saves : Slots v.mem E.sp (helperSaved E.g (readLE base E.cell 8) E.back))
      (work : HeapWork H S base v.mem mine k) : Served p lib post v := by
    obtain ⟨pc0, r, m0⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨t, path, site, mem, bit⟩ := leaveFrame (ses.code work) room
      ((same 2 (by simp)).trans top) ((same 3 (by simp [saved])).trans gp)
      ((same 4 (by simp [saved])).trans tp) ((same 20 (by simp [saved])).trans r20) ses.tls
      (ses.canary work) saves even
    exact .code path (next t site (bit.trans (same 8 (by simp [saved]))) (mem ▸ work))
  have field := h.script.field
  rw [BitVec.add_assoc] at field
  have form := h.script.form
  have linked := ses.code h.work
  obtain ⟨t, path, mem, same, state⟩ := leaveDrop (data := data) (m := u.mem) (r := u.regs) linked
    room top field
    (fun none => by
      rcases form with ⟨le, -⟩ | ⟨some, -⟩
      · exact le
      · omega) small
    (fun some => by
      rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
      · exact absurd none some
      · exact block.ptr)
  rw [← pc] at path
  refine .code path ?_
  by_cases none : cap = 0
  · rw [ite_eq_left none] at state
    subst none
    exact finish state same (mem ▸ h.saved) (mem ▸ h.work)
  rw [ite_eq_right none] at state
  obtain ⟨pc1, link, block⟩ := state
  rw [← mem] at h
  have blocks : scriptBlocks data cap = [(data, cap)] := ite_eq_right none
  have work := h.work
  rw [blocks] at work
  have call : Calling E.sp t.regs t.mem HeapService.free.base (helperEntry + 634) t :=
    ⟨pc1, rfl, link, (same 2 (by simp)).trans top, fun _ _ => rfl⟩
  refine giveBack ses frame (by decide) call (by decide) work
    (rs := [callRange E.sp, (data, cap)]) .start ⟨callRange E.sp, by simp, .refl⟩
    ⟨(data, cap), by simp, .refl⟩ block fun v site effect work2 _ => ?_
  have saves := h.keeps frame effect.keeps (Clear.apart (r := (E.sp + 120#64, 120)) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(work.away _ List.mem_cons_self).mono_right (frame.slot 120 120 (by decide)),
      (h.beside frame _ _ (by decide) (by decide) (by decide)).high⟩))
  have same2 : ∀ j ∈ 2 :: saved, v.regs j = u.regs j := fun j mem => by
    refine Eq.trans ?_ (same j mem)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact site.top.trans call.top.symm
    · exact site.kept j mem
  have linked2 := ses.code work2
  obtain ⟨pc2, r2, m2⟩ := v
  obtain ⟨rfl, -, -⟩ := site
  dsimp only at *
  obtain ⟨w, path2, pc3, regs, mem3⟩ := leaveBack (r := r2) linked2
  exact .code path2 (finish pc3 (regs ▸ same2) (mem3 ▸ saves) (mem3 ▸ work2))

end BtcLean.Impl.ISA.RV64.CoreSpend
