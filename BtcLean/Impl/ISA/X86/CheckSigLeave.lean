import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.CheckSigBody

/-!
  # The end of x86-64 EvalChecksig

  The helper frees its copy of the script code, checks the stack guard and
  returns to its caller.

  Checked claims:
  * The returned byte is the one that the body chose. A zero result stays
    zero in the whole register.
  * The caller's registers are restored and the storage is given back.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs data back guard : Word} {cap n : Nat} {H : Heap (Data p)} {lib : Library}
  {S : Word × Nat} {base : Memory} {q : Nat → Word} {checker : Word} {mine : List (Word × Nat)}
  {k : Nat} {u : State} {post : State → Prop} {code : List UInt8}

/-- The script code is freed if it has a block. The result is spilled. -/
theorem leaveDrop (linked : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (field : readLE m (sp + 76#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 31) (ptr : cap ≠ 0 → readLE m (sp + 48#64) 8 = data) :
    CheckedArrives p ⟨here + 594, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = here + 605 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else ∃ heap, Calling sp fs r heap (HeapService.free).base (here + 909) t ∧
        t.regs 7 = data ∧ Changes (spots sp [(0, 1)]) m heap ∧
        t.mem sp = (r 0).truncate 8) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have low := Counts.low (n := n) (by omega)
    have value := Counts.value (n := n) (by omega)
    have direct := Counts.inline (n := n) (by omega)
    x86_steps 1 linked ex room [top, field, low, value, direct, short, Counts.low28, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 605
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [sizeField, ite_eq_right none] at field
    have ptr := ptr none
    have low := Counts.low (n := n + 29) (by omega)
    have value := Counts.value (n := n + 29) (by omega)
    have direct := Counts.inline (n := n + 29) (by omega)
    x86_walk linked ex room [top, field, ptr, low, value, direct, Counts.biased, Counts.low28,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] 605
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    refine ⟨_, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, by spot_changes, ?_⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]
    · simp [storeLE]

/-- The spilled result is loaded again. -/
theorem leaveReload (linked : Linked p m) (room : Room p sp) (top : r 4 = sp) :
    CheckedArrives p ⟨here + 909, r, f, m, fs⟩ (fun t => t.pc = here + 605 ∧ t.fsBase = fs ∧
      (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.mem = m ∧
      (t.regs 0).truncate 8 = m sp ∧ (m sp = 0 → t.regs 0 = 0)) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 1 linked ex room [top] 605
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [calleeSaved, put_apply], rfl, ?_, ?_⟩
  · simp [put_apply, readByte]
  · intro zero
    simp [put_apply, readByte, zero]

/-- The epilogue checks the guard and restores the caller's registers. -/
theorem leaveFrame (linked : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : Slots m sp (bodySaved g guard)) (link : readLE m (sp + 184#64) 8 = back)
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 605, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 192#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Slots, bodySaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s120, s136, s144, s152, s160, s168, s176, -⟩ := saved
  x86_steps 1 linked ex room [top, s120, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s136, s144, s152, s160, s168, s176, link,
    calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

/-- From the chosen result to the caller. -/
theorem leaveHelper (ses : Session p H lib S base fs) (frame : StackFrame S 65536 184 sp)
    (room : Room p sp) (h : HelperMemory H S base mine k g sp fs checker data cap code u.mem)
    (site : CallSite sp fs q (here + 594) u) (own : H.Owned base (sp + 184#64) 8)
    (away : DisjointRead S.1 S.2 (sp + 184#64) 8) (link : readLE base (sp + 184#64) 8 = back)
    (user : back.toNat < 2 ^ 47)
    (next : ∀ v, CallSite (sp + 192#64) fs g back v →
      (v.regs 0).truncate 8 = (u.regs 0).truncate 8 ∧ (u.regs 0 = 0 → v.regs 0 = 0) →
      HeapWork H S base v.mem mine k →
      Served p lib post v) : Served p lib post u := by
  have finish {v : State} (site : CallSite sp fs q (here + 605) v)
      (saved : Slots v.mem sp (bodySaved g (readLE base (fs + 40#64) 8)))
      (bit : (v.regs 0).truncate 8 = (u.regs 0).truncate 8 ∧ (u.regs 0 = 0 → v.regs 0 = 0))
      (work : HeapWork H S base v.mem mine k) : Served p lib post v := by
    have linked := ses.code work
    have canary := ses.canary work
    have link := (work.read own away).trans link
    obtain ⟨pc, r, f, m0, fs0⟩ := v
    obtain ⟨rfl, top, kept, rfl, df⟩ := site
    dsimp only at *
    obtain ⟨-, t, path, pc, top, regs, tls, mem, same⟩ := leaveFrame (f := f) linked room top
      ses.tls canary saved link user
    exact .code path (next t ⟨pc, top, regs, tls, path.direction.trans df⟩ (same ▸ bit)
      (mem ▸ work))
  have linked := ses.code h.work
  have field := h.script.field
  rw [BitVec.add_assoc] at field
  have form := h.script.form
  have short := h.script.short
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, state⟩ := leaveDrop (f := f) (fs := fs0) (data := data) linked room top field
    (fun none => by
      rcases form with ⟨le, -⟩ | ⟨some, -⟩
      · exact le
      · omega) short
    (fun some => by
      rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
      · exact absurd none some
      · exact block.ptr)
  have df1 := path.direction.trans df
  by_cases none : cap = 0
  · rw [ite_eq_left none] at state
    subst none
    obtain ⟨pc, tls, regs, mem⟩ := state
    exact .code path (finish ⟨pc, by rw [regs]; exact top, by rw [regs]; exact kept, tls, df1⟩
      (mem ▸ h.saved) (by rw [regs]; exact ⟨rfl, id⟩) (mem ▸ h.work))
  rw [ite_eq_right none] at state
  obtain ⟨heap, call, block, keep, byte⟩ := state
  have link2 := call.changes (os := [(0, 1), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  have blocks : scriptBlocks data cap = [(data, cap)] := ite_eq_right none
  have work := h.work
  rw [blocks] at work
  have work1 := frame.changes work link2 (by decide)
  have saved1 : Slots t.mem sp (bodySaved g (readLE base (fs0 + 40#64) 8)) :=
    h.saved.changes link2 (lo := 120) (n := 64)
      (StackBlock.clearSpot sp 120 64 (by decide)) (by simp [bodySaved])
  refine .code path (CheckSig.giveBack ses frame (by decide) (by decide) call df1 (by decide)
    work1 (rs := [callRange sp, (data, cap)]) .start ⟨callRange sp, by simp, .refl⟩
      ⟨(data, cap), by simp, .refl⟩ block fun v site effect work2 _ => ?_)
  have gap (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 184)
      (low : Apart (callRange sp) (sp + o, n)) :
      H.Owned t.mem (sp + o) n ∧ Clear [(data, cap), callRange sp] (sp + o) n := by
    refine ⟨work1.owned (r := (sp + o, n)) ⟨S, by simp, frame.slot o n fit⟩,
      Clear.apart (r := (sp + o, n)) ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(work1.away _ List.mem_cons_self).mono_right (frame.slot o n fit), low⟩
  have under (o : Word) (n : Nat) (one : (4096 : Nat) ≤ (o - 18446744073709547512#64).toNat)
      (two : (o - 18446744073709547512#64).toNat + n ≤ 2 ^ 64) :
      Apart (callRange sp) (sp + o, n) := by
    have := Apart.behind (a := sp + 18446744073709547512#64) (n := n) (k := 4096)
      (o - 18446744073709547512#64) one two
    rw [BitVec.add_assoc, BitVec.add_comm _ (o - _), BitVec.sub_add_cancel] at this
    exact this.symm
  obtain ⟨own1, clear1⟩ := gap (120 : Word) 64 (by decide) (under _ _ (by decide) (by decide))
  obtain ⟨own2, clear2⟩ := gap (0 : Word) 1 (by decide) (under _ _ (by decide) (by decide))
  have saved2 := saved1.keeps (lo := 120) (n := 64) effect.keeps own1 clear1 (by simp [bodySaved])
  have byte2 : v.mem sp = (r 0).truncate 8 := by
    have := effect.keeps.read own2 clear2
    rw [show sp + (0 : Word) = sp from BitVec.add_zero sp, readByte, readByte] at this
    have := congrArg (BitVec.truncate 8) this
    simp only [BitVec.truncate_eq_setWidth] at this byte ⊢
    simpa [byte] using this
  have linked2 := ses.code work2
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
  dsimp only at *
  obtain ⟨-, w, path2, pc, tls, same, mem, bit⟩ := leaveReload (f := f2) (fs := fs2) linked2 room
    top2
  exact .code path2 (finish ⟨pc, (same 4 (by simp)).trans top2, fun j mem =>
    ((same j (List.mem_cons_of_mem _ mem)).trans (kept2 j mem)).trans (kept j mem), tls,
      path2.direction.trans df2⟩ (mem ▸ saved2)
      ⟨bit.1.trans byte2, fun none => bit.2 (byte2.trans (by rw [none]; rfl))⟩ (mem ▸ work2))

end BtcLean.Impl.ISA.X86.CheckSig
