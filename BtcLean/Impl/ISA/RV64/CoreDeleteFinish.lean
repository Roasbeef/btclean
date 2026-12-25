import BtcLean.Impl.ISA.HeapScriptMove
import BtcLean.Impl.ISA.RV64.CoreDeleteInput
import BtcLean.Impl.ISA.RV64.CoreDeleteObject
import BtcLean.Impl.ISA.RV64.CoreDeleteRest
import BtcLean.Impl.ISA.RV64.CoreDeleteStart
import BtcLean.Impl.ISA.RV64.CoreInsert

/-!
  # The exit of FindAndDelete on RV64

  Checked claims:
  * Without a match the script keeps its object and its block.
  * With a match the result takes the place of the script.
  * The caller gets its registers back.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.value)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m start : Memory} {sp cell back script data d cur : Word}
  {rs mine rest news own : List (Word × Nat)} {k cap c found : Nat} {g : Nat → Word}
  {u : State} {post : State → Prop} {out code bytes : List UInt8}

/-- What the call may change for its caller: its stack, the script object
and the script's old block. -/
def deleteRanges (sp script data : Word) (cap : Nat) : List (Word × Nat) :=
  deleteRange sp :: (script, 32) :: scriptBlocks data cap

/-- A bound may forget new blocks. -/
private theorem forget {more : List (Word × Nat)} {heap : Memory}
    (h : HeapTrail H rs m heap news) (sub : ∀ b ∈ more, b ∈ news) : HeapTrail H rs m heap more :=
  ⟨h.keeps, fun b mem => h.fresh b (sub b mem)⟩

/-- The epilogue returns to the caller. -/
private theorem finish (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (work : HeapWork H S base u.mem mine k) (pc : u.pc = delete + 772)
    (top : u.regs 2 = sp) (global : u.regs 3 = g 3) (thread : u.regs 4 = g 4)
    (slots : Slots u.mem sp (deleteSaved g (readLE base cell 8) back)) (even : back.toNat % 2 = 0)
    (next : ∀ v, CallSite (sp + 224#64) g back v → v.mem = u.mem → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc1, top1, kept1, mem1⟩ := deleteLeave (ses.code work) (frame.room ses) top
    (frame.seen ses work) slots even global thread
  exact .code path (next t ⟨pc1, top1, kept1⟩ mem1)

/-- Without a match the script keeps its object and its block. -/
theorem deleteDrop (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start (scriptBlocks data cap ++ rest) news k g sp cell back cur d c
      out u.mem)
    (source : DeleteInput H S base start (scriptBlocks data cap ++ rest) sp script data cap code)
    (pc : u.pc = delete + 536) (top : u.regs 2 = sp) (global : u.regs 3 = g 3)
    (thread : u.regs 4 = g 4) (none : u.regs 19 = word 0)
    (size : u.regs 22 = word (sizeField c out.length)) (even : back.toNat % 2 = 0)
    (next : ∀ v, CallSite (sp + 224#64) g back v →
      Extended H S base start v.mem rest (deleteRanges sp script data cap) k script data cap code →
      Served p lib post v) : Served p lib post u := by
  have finish2 {v : State}
      (h : DeleteFrame H S base start (scriptBlocks data cap ++ rest) news k g sp cell back cur
        v.mem) (pc : v.pc = delete + 772) (top : v.regs 2 = sp) (global : v.regs 3 = g 3)
      (thread : v.regs 4 = g 4) : Served p lib post v := by
    refine finish ses frame h.work pc top global thread h.saved even fun w site mem =>
      next w site ?_
    rw [mem]
    refine ⟨source.now frame h.trail, h.work, ?_⟩
    have := (forget (more := []) h.trail (by simp)).parts (rs := deleteRanges sp script data cap)
      (by simpa [deleteRanges] using Or.inl Part.refl)
    simpa using this.listed (more := scriptBlocks data cap)
      (by simp +contextual [deleteRanges])
  have room := frame.room ses
  have linked := ses.code h.frame.work
  have form := h.object.form
  have ptr (some : c ≠ 0) : readLE u.mem (sp + 72#64) 8 = d := by
    rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have inline (none : c = 0) : out.length ≤ 28 := by
    rcases form with ⟨short, -⟩ | ⟨some, -⟩
    · exact short
    · omega
  have short := h.object.short
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, ⟨zero, pc1, mem1, same⟩ | ⟨some, call, block⟩⟩ :=
    dropResult linked room top none size short inline ptr
  · subst zero
    exact .code path (finish2 (mem1 ▸ h.frame) pc1 ((same 2 (by simp)).trans top)
      ((same 3 (by simp)).trans global) ((same 4 (by simp)).trans thread))
  · have blocks : scriptBlocks d c = [(d, c)] := ite_eq_right some
    have large : 28 < c := by
      rcases form with ⟨-, -, none, -⟩ | ⟨large, -⟩
      · exact absurd none some
      · exact large
    have first := h.frame
    have known := h.known (d, c) (by simp [blocks])
    rw [blocks, List.singleton_append] at first
    obtain rfl : t.mem = m0 := call.mem
    refine .code path (giveBack ses frame (by decide) call (by decide) first.work first.trail
      (deleteScratch sp) ⟨(d, c), by simp [known], .refl⟩ block fun v site effect work trail => ?_)
    have frame2 := first.called frame effect.keeps (by simp [h.away large]) work trail
    have linked2 := ses.code work
    obtain ⟨pc2, r2, m2⟩ := v
    obtain ⟨pc2, top2, same⟩ := site
    dsimp only at *
    subst pc2
    obtain ⟨t3, path3, rfl⟩ := (released (r := r2) linked2).1
    exact .code path3 (finish2 frame2 rfl top2 ((same 3 (by simp [saved])).trans global)
      ((same 4 (by simp [saved])).trans thread))

/-- The local object replaces the script's object. -/
private theorem replace (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (work : HeapWork H S base u.mem (scriptBlocks d c ++ rest) k)
    (trail : HeapTrail H (deleteRanges sp script data cap) start u.mem news)
    (known : ∀ b ∈ scriptBlocks d c, b ∈ news)
    (slots : Slots u.mem sp (deleteSaved g (readLE base cell 8) back))
    (object : HeapScript u.mem (sp + 72#64) d c bytes)
    (inside : Part (script, 32) S) (away : Apart (deleteRange sp) (script, 32))
    (align : script.toNat % 8 = 0) (pc : u.pc = delete + 634) (top : u.regs 2 = sp)
    (global : u.regs 3 = g 3) (thread : u.regs 4 = g 4) (ref : u.regs 24 = script)
    (size : u.regs 18 = word (sizeField c bytes.length)) (even : back.toNat % 2 = 0)
    (next : ∀ v d, CallSite (sp + 224#64) g back v →
      Extended H S base start v.mem rest (deleteRanges sp script data cap) k script d c bytes →
      Served p lib post v) : Served p lib post u := by
  have room := frame.room ses
  have linked := ses.code work
  have access := (ses.stack inside).2
  have apart : Apart (script, 32) (sp + 72#64, 32) :=
    (away.mono (deletePart sp 72 32 (by decide))).symm
  have field : readLE u.mem (sp + 100#64) 4 = word (sizeField c bytes.length) := by
    have := object.field
    rwa [BitVec.add_assoc] at this
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc1, same, copy⟩ := copyObject linked room top ref access align apart.reads
    (size.trans field.symm)
  have moved := object.moved copy fun some =>
    ((work.away (d, c) (by simp [scriptBlocks_some some])).symm.mono inside).heads le_rfl
      (by rcases object.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
          · omega
          · exact block.fits)
  have work1 := work.changes copy.changes fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨S, by simp, inside⟩
  have trail1 := trail.changes copy.changes
    (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact work.owned (r := (script, 32)) ⟨S, by simp, inside⟩)
    (fun r mem => ⟨r, by simp_all [deleteRanges], .refl⟩)
  have slots1 : Slots t.mem sp (deleteSaved g (readLE base cell 8) back) := by
    refine slots.changes copy.changes (lo := 104) (n := 120) (.single ?_) (by simp [deleteSaved])
    exact (away.mono (deletePart sp 104 120 (by decide))).symm.reads
  refine .code path (finish ses frame work1 pc1 ((same 2 (by simp)).trans top)
    ((same 3 (by simp)).trans global) ((same 4 (by simp)).trans thread) slots1 even
    fun v site mem => next v (movedData script d c) site ?_)
  rw [mem]
  refine ⟨moved, ?_, ?_⟩ <;> rw [scriptBlocks_moved]
  · exact work1
  · exact forget trail1 known

/-- With a match the result replaces the script. -/
theorem deletePublish (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (source : DeleteInput H S base start (scriptBlocks data cap ++ rest) sp script data cap code)
    (few : code.length < 2 ^ 30)
    (state : Tailed H S base start (scriptBlocks data cap ++ rest) k g sp cell back script cur
      found bytes u) (even : back.toNat % 2 = 0)
    (next : ∀ v d c, CallSite (sp + 224#64) g back v →
      Extended H S base start v.mem rest (deleteRanges sp script data cap) k script d c bytes →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨d, c, news, steps, pc, top, -, ref, global, thread, size, h⟩ := state
  have linked := ses.code h.frame.work
  have old := source.now frame h.frame.trail
  have form := old.form
  have ptr (some : cap ≠ 0) : readLE u.mem script 8 = data := by
    rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have inline (none : cap = 0) : code.length ≤ 28 := by
    rcases form with ⟨short, -⟩ | ⟨some, -⟩
    · exact short
    · omega
  have wide := h.frame.trail.parts (rs := deleteRanges sp script data cap)
    (by simpa [deleteRanges] using Or.inl Part.refl)
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, ⟨zero, pc1, mem1, same⟩ | ⟨some, call, block⟩⟩ :=
    releaseOld linked ref (source.access ses) source.align old.field few inline ptr
  · subst zero
    exact .code path (replace ses frame (news := news) (mem1 ▸ h.frame.work.fewer) (mem1 ▸ wide)
      h.known (mem1 ▸ h.frame.saved) (mem1 ▸ h.object) source.inside source.away source.align pc1
      ((same 2 (by simp)).trans top) ((same 3 (by simp)).trans global)
      ((same 4 (by simp)).trans thread) ((same 24 (by simp)).trans ref)
      ((same 18 (by simp)).trans size) even fun v d => next v d c)
  · have blocks : scriptBlocks data cap = [(data, cap)] := ite_eq_right some
    rw [top] at call
    obtain rfl : t.mem = m0 := call.mem
    have work1 := h.frame.work.perm (rest := (data, cap) :: (scriptBlocks d c ++ rest))
      (by rw [blocks]; exact List.perm_middle)
    refine .code path (giveBack ses frame (by decide) call (by decide) work1 wide
      ⟨deleteRange sp, by simp [deleteRanges], ?_⟩ ⟨(data, cap),
        by simp [deleteRanges, blocks], .refl⟩ block fun v site effect work2 trail2 => ?_)
    · obtain ⟨r, mem, part⟩ := deleteScratch sp
      exact List.mem_singleton.mp mem ▸ part
    have away1 : Apart (data, cap) S := work1.away _ List.mem_cons_self
    have gap : ∀ r ∈ [(data, cap), callRange sp], r = callRange sp ∨ Apart r S := by simp [away1]
    obtain ⟨own2, clear2⟩ := h.frame.slot frame gap 104 120 (by decide)
    obtain ⟨own3, clear3⟩ := h.frame.slot frame gap 72 32 (by decide)
    have slots2 := h.frame.saved.keeps effect.keeps own2 clear2 (by simp [deleteSaved])
    have scratch : Part (callRange sp) S := frame.scratch (by decide) _ (by simp)
    obtain ⟨inner, gapInner⟩ : (∃ b ∈ S :: (data, cap) :: (scriptBlocks d c ++ rest),
        Part (d, bytes.length) b) ∧ Clear [(data, cap), callRange sp] d bytes.length := by
      rcases h.object.form with ⟨short, rfl, -, -⟩ | ⟨some, inBlock⟩
      · have part : Part (sp + 72#64, bytes.length) (sp + 72#64, 32) := .head (by omega)
        exact ⟨⟨S, by simp, part.trans (frame.slot 72 32 (by decide))⟩,
          fun r mem i lt => clear3 r mem i (by omega)⟩
      · have part : Part (d, bytes.length) (d, c) := .head inBlock.fits
        have own : (d, c) ∈ scriptBlocks d c ++ rest := by simp [scriptBlocks_some some]
        refine ⟨⟨(d, c), by simp [own], part⟩, .apart (r := (d, bytes.length)) ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨((List.pairwise_cons.mp work1.apart).1 _ own).mono_right part,
          ((work1.away _ (List.mem_cons_of_mem _ own)).symm.mono scratch).mono_right part⟩
    have object2 := h.object.keeps effect.keeps own3
      (work1.owned (r := (d, bytes.length)) inner) clear3 gapInner
    have linked2 := ses.code work2
    obtain ⟨pc2, r2, m2⟩ := v
    obtain ⟨pc2, top2, same⟩ := site
    dsimp only at *
    subst pc2
    obtain ⟨t3, path3, rfl⟩ := (released (r := r2) linked2).2
    exact .code path3 (replace ses frame (news := news) work2.fewer trail2 h.known slots2 object2
      source.inside source.away source.align rfl top2 ((same 3 (by simp [saved])).trans global)
      ((same 4 (by simp [saved])).trans thread) ((same 24 (by simp [saved])).trans ref)
      ((same 18 (by simp [saved])).trans size) even fun v d => next v d c)

end BtcLean.Impl.ISA.RV64.CoreSpend
