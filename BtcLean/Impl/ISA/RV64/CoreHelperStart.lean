import BtcLean.Impl.ISA.RV64.CoreHelperCopy
import BtcLean.Impl.ISA.RV64.CoreHelperEnter
import BtcLean.Impl.ISA.RV64.CoreHelperMemory
import BtcLean.Impl.ISA.RV64.CoreStorage

/-!
  # The private script code of RV64 EvalChecksig

  The helper works on its own copy of the script code. The caller passes
  any range of up to 32 KiB. The copy lives inside the frame or in a heap
  block, and the later code sees only a script object.

  Checked claims:
  * From the function entry the helper reaches +366 with its arguments in
    registers and the script code in its object.
  * A script of more than 28 bytes adds one heap block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {start d : Word} {mine : List (Word × Nat)} {k cap s : Nat} {E : HelperCall}
  {code : List UInt8} {u v : State} {post : State → Prop}

/-- The form of the object before its size field is stored. -/
inductive CopyPlan (m : Memory) (sp d : Word) (n : Nat) : Nat → Nat → Prop where
  /-- The bytes go to the object. -/
  | inline (short : n ≤ 28) (place : d = sp + 56#64) : CopyPlan m sp d n 0 n
  /-- The bytes go to a block. -/
  | block (long : 28 < n) (ptr : readLE m (sp + 56#64) 8 = d)
      (room : readLE m (sp + 64#64) 4 = word n) : CopyPlan m sp d n n (n + 29)

/-- The copy completes the record of the helper. -/
private theorem copyFinish (ses : Session p H lib S base E.cell)
    (frame : StackFrame S 65536 240 E.sp)
    (work : HeapWork H S base v.mem (scriptBlocks d cap ++ mine) k)
    (pc : v.pc = helperEntry + 340) (hold : HelperHold E v.regs) (place : v.regs 6 = d)
    (first : v.regs 12 = start) (count : v.regs 24 = word code.length)
    (last : v.regs 27 = start + word code.length) (size : v.regs 25 = word s)
    (saves : Slots v.mem E.sp (helperSaved E.g (readLE base E.cell 8) E.back))
    (plan : CopyPlan v.mem E.sp d code.length cap s) (small : code.length ≤ heapLimit)
    (read : Span p.readable start code.length) (own : H.Owned base start code.length)
    (gap : Apart S (start, code.length))
    (bytes : ShaReply.argument base start (word code.length) = code)
    (next : ∀ t, t.pc = helperEntry + 366 → HelperHold E t.regs →
      HelperMemory H S base mine k E d cap code t.mem → Served p lib post t) :
    Served p lib post v := by
  have limit : code.length < 2 ^ 31 := lt_of_le_of_lt small (by decide)
  have value : (word code.length).toNat = code.length := X86.Counts.value (by omega)
  have inside : ∃ q ∈ S :: (scriptBlocks d cap ++ mine), Part (d, code.length) q := by
    cases plan with
    | inline short place =>
      exact ⟨S, by simp, place ▸ (Part.head short).trans (frame.slot 56 28 (by decide))⟩
    | block long =>
      exact ⟨(d, code.length), by simp [scriptBlocks_some long], .refl⟩
  have apart : Apart (d, code.length) (start, code.length) := by
    obtain ⟨q, mem, part⟩ := inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact gap.mono part
    · exact (work.foreign (r := (start, code.length)) own mem).mono part
  have clear (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 240)
      (off : (o - 56#64).toNat + n ≤ 2 ^ 64 ∧ 28 ≤ (o - 56#64).toNat) :
      Apart (d, code.length) (E.sp + o, n) := by
    cases plan with
    | inline short place =>
      have := Apart.behind (a := E.sp + 56#64) (n := n) (k := 28) (o - 56#64) off.2 off.1
      rw [BitVec.add_assoc, BitVec.add_comm _ (o - _), BitVec.sub_add_cancel] at this
      exact place ▸ this.symm.mono (Part.head short)
    | block long =>
      exact (work.away (d, code.length) (by simp [scriptBlocks_some long])).mono_right
        (frame.slot o n fit)
  obtain ⟨pc0, r, m⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc, copied, kept⟩ := copyBytes (ses.code work) (frame.room ses)
    hold.all.1 place first count last size (by omega) read (ses.writable work inside) apart.reads
  have one : Changes (spots E.sp [(84, 4)]) m (storeLE 4 m (E.sp + 84#64) (word s)) :=
    storeLE_changes
  have work1 := frame.changes work one (by decide)
  have work2 := work1.changes copied.changes (by simpa using inside)
  have saves1 := saves.changes one (lo := 120) (n := 120)
    (StackBlock.clearSpot E.sp 120 120 (by decide)) (by simp [helperSaved])
  have saves2 := saves1.changes copied.changes (lo := 120) (n := 120)
    (.single (clear 120 120 (by decide) (by decide)).reads) (by simp [helperSaved])
  have fits : s < 2 ^ 32 := by cases plan <;> omega
  have field : readLE t.mem (E.sp + 84#64) 4 = word s :=
    (copied.changes.read (.single (clear 84 4 (by decide) (by decide)).reads)).trans
      ((X86.StackReads.four ..).trans (X86.Counts.low fits))
  refine .code path (next t pc (fun w mem => (kept w.1 ?_).trans (hold w mem))
    ⟨work2, ⟨?_, ?_⟩, saves2⟩)
  · simp only [HelperCall.live, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [helperCopyKept]
  · rw [BitVec.add_assoc]
    cases plan with
    | inline short place => exact .inl ⟨short, place, rfl, field⟩
    | block long ptr room =>
      have away := work.away (d, code.length) (by simp [scriptBlocks_some long])
      refine .inr ⟨long, ?_, ?_, ?_, le_rfl, limit⟩
      · rw [BitVec.add_assoc]; exact field
      · exact ((copied.changes.read (.single
          (away.mono_right (frame.slot 56 8 (by decide))).reads)).trans
            (one.read (StackBlock.clearSpot E.sp 56 8 (by decide)))).trans ptr
      · rw [BitVec.add_assoc]
        exact ((copied.changes.read (.single
          (away.mono_right (frame.slot 64 4 (by decide))).reads)).trans
            (one.read (StackBlock.clearSpot E.sp 64 4 (by decide)))).trans room
  · rw [copied.argument (by omega), work1.argument (value.symm ▸ own) (value.symm ▸ gap.reads)]
    exact bytes

/-- From the function entry to the end of the copy. -/
theorem startHelper (ses : Session p H lib S base E.cell) (frame : StackFrame S 65536 240 E.sp)
    (work : HeapWork H S base u.mem mine (k + 1)) (pc : u.pc = helperEntry)
    (top : u.regs 2 = E.sp + 240#64) (kept : ∀ j ∈ saved, u.regs j = E.g j)
    (link : u.regs 1 = E.back) (sig : u.regs 10 = E.sig) (key : u.regs 11 = E.key)
    (first : u.regs 12 = start) (last : u.regs 13 = start + word code.length)
    (flags : u.regs 15 = X86.Eval.Consensus.argument E.flags) (checker : u.regs 16 = E.checker)
    (kind : u.regs 17 = versionWord E.version)
    (errArg : readLE u.mem (E.sp + 240#64) 8 = E.err)
    (errRead : DataAccess p.readable (E.sp + 240#64) 8)
    (outArg : readLE u.mem (E.sp + 248#64) 8 = E.out)
    (outRead : DataAccess p.readable (E.sp + 248#64) 8)
    (small : code.length ≤ heapLimit) (read : Span p.readable start code.length)
    (own : H.Owned base start code.length) (gap : Apart S (start, code.length))
    (bytes : ShaReply.argument base start (word code.length) = code)
    (next : ∀ t d cap, t.pc = helperEntry + 366 → HelperHold E t.regs →
      HelperMemory H S base mine k E d cap code t.mem → Served p lib post t) :
    Served p lib post u := by
  have limit : code.length < 2 ^ 30 := lt_of_le_of_lt small (by decide)
  have room := frame.room ses
  obtain ⟨pc0, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, hold, r24, r25, r26, r27, keep, saves, state⟩ := helperEnter (ses.code work)
    room top kept link (frame.seen ses work) sig key first last limit flags checker kind errArg
    errRead outArg outRead
  rw [show helperEntry + 0 = helperEntry from BitVec.add_zero _] at path
  have work1 := frame.changes work keep (by decide)
  refine .code path ?_
  by_cases short : code.length ≤ 28
  · rw [ite_eq_left short] at state
    obtain ⟨pc1, r1, m1⟩ := t
    dsimp only at *
    obtain ⟨rfl, r12⟩ := state
    obtain ⟨t2, path2, pc2, r6, kept2, mem2⟩ := copyInline (ses.code work1) hold.all.1
    refine .code path2 (copyFinish ses frame (d := E.sp + 56#64) (cap := 0) ?_ pc2
      (fun w mem => (kept2 w.1 ?_).trans (hold w mem)) r6 ((kept2 12 (by simp)).trans r12)
      ((kept2 24 (by simp)).trans r24) ((kept2 27 (by simp)).trans r27)
      ((kept2 25 (by simp)).trans r25) (mem2 ▸ saves) (.inline short rfl) small read own gap bytes
      fun t => next t _ _)
    · rw [scriptBlocks_none, mem2]
      exact work1.fewer
    · simp only [HelperCall.live, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [helperCopyKept]
  · rw [ite_eq_right short] at state
    obtain ⟨pc1, link1, r10, spill⟩ := state
    have call : Calling E.sp t.regs t.mem HeapService.malloc.base (helperEntry + 322) t :=
      ⟨pc1, rfl, link1, hold.all.1, fun _ _ => rfl⟩
    refine request ses frame (by decide) call (by decide) work1 (rs := [callRange E.sp]) .start
      ⟨callRange E.sp, by simp, .refl⟩ r10 (by omega) small fun v site grant work2 _ => ?_
    have hold2 : HelperHold E v.regs := hold.same fun j mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact site.top.trans hold.all.1.symm
      · exact site.kept j mem
    have saves2 := saves.keeps (lo := 120) (n := 120) grant.keeps
      (work1.owned (r := (E.sp + 120#64, 120)) ⟨S, by simp, frame.slot 120 120 (by decide)⟩)
      (StackBlock.clearSpot (os := [(18446744073709547520#64, 4096)]) E.sp 120 120
        (by decide)) (by simp [helperSaved])
    have spill2 := (grant.keeps.read
      (work1.owned (r := (E.sp + 8#64, 8)) ⟨S, by simp, frame.slot 8 8 (by decide)⟩)
      (StackBlock.clearSpot (os := [(18446744073709547520#64, 4096)]) E.sp 8 8
        (by decide))).trans spill
    obtain ⟨pc3, r3, m3⟩ := v
    obtain ⟨rfl, top3, kept3⟩ := site
    dsimp only at *
    obtain ⟨t4, path4, pc4, r6, r12, r25', kept4, mem4⟩ := copyResume (dst := r3 10)
      (ses.code work2) room top3 rfl grant.nonzero spill2 ((kept3 25 (by simp [saved])).trans r25)
      ((kept3 26 (by simp [saved])).trans r26) (by omega) limit
    have keep4 : Changes (spots E.sp [(56, 16)]) m3 t4.mem := by
      rw [mem4]
      exact X86.StackReads.spot (X86.StackReads.spot .refl _ (by decide)) _ (by decide)
    refine .code path4 (copyFinish ses frame (d := r3 10) (cap := code.length) ?_ pc4
      (fun w mem => (kept4 w.1 ?_).trans (hold2 w mem)) r6 r12
      ((kept4 24 (by simp)).trans ((kept3 24 (by simp [saved])).trans r24))
      ((kept4 27 (by simp)).trans ((kept3 27 (by simp [saved])).trans r27)) r25'
      (saves2.changes keep4 (lo := 120) (n := 120) (StackBlock.clearSpot E.sp 120 120 (by decide))
        (by simp [helperSaved])) (.block (by omega) ?_ ?_) small read own gap bytes
      fun t => next t _ _)
    · rw [scriptBlocks_some (by omega)]
      exact frame.changes work2 keep4 (by decide)
    · simp only [HelperCall.live, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [helperCopyKept]
    · rw [mem4]
      rv_norm [BitVec.add_zero]
    · rw [mem4]
      rv_norm [X86.Counts.low (n := code.length) (by omega)]

end BtcLean.Impl.ISA.RV64.CoreSpend
