import BtcLean.Impl.ISA.HeapScriptMove
import BtcLean.Impl.ISA.X86.CheckSigDeleteEnter
import BtcLean.Impl.ISA.X86.CheckSigDeleteTail
import BtcLean.Impl.ISA.X86.CheckSigInsert

/-!
  # The end of FindAndDelete on x86-64

  Without a match the local result is dropped and the script stays as it
  is. With a match the script's old block is freed and the local object
  replaces the script's object.

  Checked claims:
  * The function returns with its caller's registers.
  * The script object holds the result and owns its block, if it has one.
  * Every other block of the result has been freed.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m start : Memory} {fs sp back script data d cur site : Word}
  {rs mine rest news : List (Word × Nat)} {k cap c found : Nat} {g q : Nat → Word}
  {u w : State} {post : State → Prop} {out code bytes : List UInt8}

/-- What the call may change for its caller: its stack, the script object
and the script's old block. -/
def deleteRanges (sp script data : Word) (cap : Nat) : List (Word × Nat) :=
  deleteRange sp :: (script, 32) :: scriptBlocks data cap

/-- A bound may forget new blocks. -/
private theorem forget {more : List (Word × Nat)} {heap : Memory}
    (h : HeapTrail H rs m heap news) (sub : ∀ b ∈ more, b ∈ news) : HeapTrail H rs m heap more :=
  ⟨h.keeps, fun b mem => h.fresh b (sub b mem)⟩

/-- The epilogue returns to the caller. -/
private theorem finish (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (work : HeapWork H S base u.mem mine k) (pc : u.pc = delete + 1095) (tls : u.fsBase = fs)
    (top : u.regs 4 = sp) (df : u.directionFlag = false)
    (saved : Slots u.mem sp (deleteSaved g (readLE base (fs + 40#64) 8) back))
    (user : back.toNat < 2 ^ 47)
    (next : ∀ v, CallSite (sp + 192#64) fs g back v → v.mem = u.mem → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pc0, r, f, m0, fs0⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pc1, top1, kept1, tls1, mem1⟩ := deleteLeave (f := f) (fs := fs0)
    (ses.code work) (frame.room ses (by decide)) top ses.tls (ses.canary work) saved user
  exact .code path (next t ⟨pc1, top1, kept1, tls1, path.direction.trans df⟩ mem1)

/-- free. -/
private theorem DeleteMemory.giveBack (ses : Session p H lib S base fs)
    (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start ((d, c) :: mine) news k g sp fs back script cur u.mem)
    (call : Calling sp fs q m (HeapService.free).base site u) (df : u.directionFlag = false)
    (user : site.toNat < 2 ^ 47) (known : (d, c) ∈ news) (block : u.regs 7 = d)
    (next : ∀ v, CallSite sp fs q site v →
      DeleteMemory H S base start mine news k g sp fs back script cur v.mem → Served p lib post v) :
    Served p lib post u := by
  refine CheckSig.giveBack ses frame (by decide) (by decide) call df user h.work h.trail
    (deleteScratch sp) ⟨(d, c), by simp [known], .refl⟩ block fun v site effect work trail => ?_
  obtain ⟨saved, args, iter⟩ := h.slots frame effect.keeps
    (by simp [h.work.away _ List.mem_cons_self])
  exact next v site ⟨work, trail, saved, args, iter⟩

/-- Without a match the script keeps its object and its block. -/
theorem deleteDrop (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (h : DeleteMemory H S base start (scriptBlocks d c ++ (scriptBlocks data cap ++ rest)) news k g
      sp fs back script cur u.mem)
    (known : ∀ b ∈ scriptBlocks d c, b ∈ news) (result : DeleteResult u.mem sp d c out)
    (source : DeleteInput H S base start (scriptBlocks data cap ++ rest) sp script data cap code)
    (site : CallSite sp fs u.regs (delete + 895) u) (none : u.regs 13 = word 0)
    (user : back.toNat < 2 ^ 47)
    (next : ∀ v, CallSite (sp + 192#64) fs g back v →
      Extended H S base start v.mem rest (deleteRanges sp script data cap) k script data cap code →
      Served p lib post v) : Served p lib post u := by
  have finish2 {v : State}
      (h : DeleteMemory H S base start (scriptBlocks data cap ++ rest) news k g sp fs back script
        cur v.mem) (pc : v.pc = delete + 1095) (tls : v.fsBase = fs) (top : v.regs 4 = sp)
      (df : v.directionFlag = false) : Served p lib post v := by
    refine finish ses frame h.work pc tls top df h.saved user fun w site mem => next w site ?_
    rw [mem]
    refine ⟨source.now frame h.trail, h.work, ?_⟩
    have := (forget (more := []) h.trail (by simp)).parts (rs := deleteRanges sp script data cap)
      (by simpa [deleteRanges] using Or.inl Part.refl)
    simpa using this.listed (more := scriptBlocks data cap)
      (by simp +contextual [deleteRanges])
  have room := frame.room ses (by decide)
  have linked := ses.code h.work
  have form := result.script.form
  have ptr (some : c ≠ 0) : readLE u.mem (sp + 80#64) 8 = d := by
    rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have inline (none : c = 0) : out.length ≤ 28 := by
    rcases form with ⟨short, -⟩ | ⟨some, -⟩
    · exact short
    · omega
  obtain ⟨pc, top, -, tls, df⟩ := site
  have short := result.script.short
  have spill := result.spill
  obtain ⟨pc0, r, f, m0, fs0⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, state⟩ := tailDrop (f := f) (fs := fs0) linked room top none out.length
    spill inline short ptr
  have df1 := path.direction.trans df
  by_cases zero : c = 0
  · rw [ite_eq_left zero] at state
    obtain ⟨pc1, tls1, top1, mem1⟩ := state
    subst zero
    exact .code path (finish2 (mem1 ▸ h) pc1 tls1 top1 df1)
  · rw [ite_eq_right zero] at state
    obtain ⟨call, block⟩ := state
    have blocks : scriptBlocks d c = [(d, c)] := ite_eq_right zero
    rw [blocks] at h known
    have link := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
    refine .code path ((h.stores frame link (by decide) (by decide) (by decide)
      (by decide)).giveBack ses frame call df1 (by decide) (known _ (by simp)) block
      fun v site mem => ?_)
    have linked2 := ses.code mem.work
    obtain ⟨pc2, top2, -, tls2, df2⟩ := site
    obtain ⟨pc2', r2, f2, m2, fs2⟩ := v
    dsimp only at *
    subst pc2 tls2
    have step : CheckedArrives p ⟨delete + 1153, r2, f2, m2, fs2⟩ (fun t => t.pc = delete + 1095 ∧
        t.fsBase = fs2 ∧ t.regs 4 = r2 4 ∧ t.mem = m2) := by
      have ex := (linked2 .delete).2
      replace linked2 := (linked2 .delete).1
      simp only [Code.base, Code.image] at linked2 ex
      x86_block linked2 1095
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
    obtain ⟨-, t3, path3, pc3, tls3, top3, mem3⟩ := step
    exact .code path3 (finish2 (mem3 ▸ mem) pc3 tls3 (top3.trans top2) (path3.direction.trans df2))

/-- The local object replaces the script's object. -/
private theorem replace (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (work : HeapWork H S base u.mem (scriptBlocks d c ++ rest) k)
    (trail : HeapTrail H (deleteRanges sp script data cap) start u.mem news)
    (known : ∀ b ∈ scriptBlocks d c, b ∈ news)
    (saved : Slots u.mem sp (deleteSaved g (readLE base (fs + 40#64) 8) back))
    (ref : readLE u.mem (sp + 16#64) 8 = script)
    (object : HeapScript u.mem (sp + 80#64) d c bytes)
    (inside : Part (script, 32) S) (away : Apart (deleteRange sp) (script, 32))
    (pc : u.pc = delete + 1025) (tls : u.fsBase = fs) (top : u.regs 4 = sp)
    (df : u.directionFlag = false) (size : u.regs 5 = word (sizeField c bytes.length))
    (user : back.toNat < 2 ^ 47)
    (next : ∀ v d, CallSite (sp + 192#64) fs g back v →
      Extended H S base start v.mem rest (deleteRanges sp script data cap) k script d c bytes →
      Served p lib post v) : Served p lib post u := by
  have room := frame.room ses (by decide)
  have linked := ses.code work
  have access : UserSpan p.writable script 32 := span_part ses.write inside (by norm_num)
  have own := deleteObject sp
  have apart : Apart (script, 32) (sp + 80#64, 32) := (away.mono own).symm
  have field : readLE u.mem (sp + 108#64) 4 = word (sizeField c bytes.length) := by
    have := object.field
    rwa [BitVec.add_assoc] at this
  have short := object.short
  obtain ⟨pc0, r, f, m0, fs0⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pc1, tls1, top1, -, copy⟩ := tailObject (f := f) (fs := fs0) linked room top
    ref access apart.reads size (by unfold sizeField; split <;> omega) field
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
  have saved1 : Slots t.mem sp (deleteSaved g (readLE base (fs0 + 40#64) 8) back) := by
    refine saved.changes copy.changes (lo := 120) (n := 72) (.single ?_) (by simp [deleteSaved])
    exact (away.mono (deleteFrame sp (os := [(120, 72)]) (by decide) (sp + 120#64, 72)
      (by simp [spots]))).symm.reads
  refine .code path (finish ses frame work1 pc1 tls1 top1 (path.direction.trans df) saved1 user
    fun v site mem => next v (movedData script d c) site ?_)
  rw [mem]
  refine ⟨moved, ?_, ?_⟩ <;> rw [scriptBlocks_moved]
  · exact work1
  · exact forget trail1 known

/-- With a match the result replaces the script. -/
theorem deletePublish (ses : Session p H lib S base fs) (frame : StackFrame S 4112 192 sp)
    (source : DeleteInput H S base start (scriptBlocks data cap ++ rest) sp script data cap code)
    (state : Tailed H S base start (scriptBlocks data cap ++ rest) k g sp fs back script cur found
      bytes u) (user : back.toNat < 2 ^ 47)
    (next : ∀ v d c, CallSite (sp + 192#64) fs g back v →
      Extended H S base start v.mem rest (deleteRanges sp script data cap) k script d c bytes →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨d, c, news, steps, site, -, size, known, h, object⟩ := state
  have room := frame.room ses (by decide)
  have linked := ses.code h.work
  have old := source.now frame h.trail
  have ref : readLE u.mem (sp + 16#64) 8 = script := h.args (16, script) (by simp [deleteArgs])
  have ptr (some : cap ≠ 0) : readLE u.mem script 8 = data := by
    rcases old.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have inline (none : cap = 0) : code.length ≤ 28 := by
    rcases old.form with ⟨short, -⟩ | ⟨some, -⟩
    · exact short
    · omega
  have wide := h.trail.parts (rs := deleteRanges sp script data cap)
    (by simpa [deleteRanges] using Or.inl Part.refl)
  obtain ⟨pc, top, -, tls, df⟩ := site
  obtain ⟨pc0, r, f, m0, fs0⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, state⟩ := tailRelease (f := f) (fs := fs0) linked room top ref
    (source.access ses) cap code.length old.field inline old.short ptr
  have df1 := path.direction.trans df
  by_cases zero : cap = 0
  · rw [ite_eq_left zero] at state
    obtain ⟨pc1, tls1, top1, size1, -, mem1⟩ := state
    subst zero
    refine .code path (replace ses frame (news := news) (mem1 ▸ h.work.fewer) (mem1 ▸ wide) known
      (mem1 ▸ h.saved) (mem1 ▸ ref) (mem1 ▸ object) source.inside source.away pc1 tls1 top1 df1
      (size1.trans size) user fun v d => next v d c)
  · rw [ite_eq_right zero] at state
    obtain ⟨call, block⟩ := state
    have blocks : scriptBlocks data cap = [(data, cap)] := ite_eq_right zero
    have link := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
    have mem1 := h.stores frame link (by decide) (by decide) (by decide) (by decide)
    have object1 := h.object object frame link (by decide) (by decide)
    have work1 := mem1.work.perm (rest := (data, cap) :: (scriptBlocks d c ++ rest))
      (by rw [blocks]; exact List.perm_middle)
    have wide1 := mem1.trail.parts (rs := deleteRanges sp script data cap)
      (by simpa [deleteRanges] using Or.inl Part.refl)
    refine .code path (CheckSig.giveBack ses frame (by decide) (by decide) call df1 (by decide)
      work1 wide1 ⟨deleteRange sp, by simp [deleteRanges], ?_⟩ ⟨(data, cap),
        by simp [deleteRanges, blocks], .refl⟩ block fun v site effect work2 trail2 => ?_)
    · obtain ⟨r, mem, part⟩ := deleteScratch sp
      exact List.mem_singleton.mp mem ▸ part
    have away1 : Apart (data, cap) S := work1.away _ List.mem_cons_self
    obtain ⟨saved2, args2, -⟩ := mem1.slots frame effect.keeps (by simp [away1])
    have objectPart : Part (sp + 80#64, 32) S := frame.slot 80 32 (by decide)
    have scratch : Apart (callRange sp) (sp + 80#64, 32) :=
      .of_reads (DisjointRead.atOffsets (dst := 18446744073709547512#64) (width := 4096)
        (src := 80) (count := 32) sp (by decide))
    have clear {r : Word × Nat} (one : Apart (data, cap) r) (two : Apart (callRange sp) r) :
        Clear [(data, cap), callRange sp] r.1 r.2 := .apart (by simp [one, two])
    obtain ⟨inner, gapInner⟩ : (∃ b ∈ S :: (data, cap) :: (scriptBlocks d c ++ rest),
        Part (d, bytes.length) b) ∧ Clear [(data, cap), callRange sp] d bytes.length := by
      rcases object1.form with ⟨short, rfl, -, -⟩ | ⟨some, inBlock⟩
      · have part : Part (sp + 80#64, bytes.length) (sp + 80#64, 32) := .head (by omega)
        exact ⟨⟨S, by simp, part.trans objectPart⟩, clear (r := (sp + 80#64, bytes.length))
          (away1.mono_right (part.trans objectPart)) (scratch.mono_right part)⟩
      · have part : Part (d, bytes.length) (d, c) := .head inBlock.fits
        have own : (d, c) ∈ scriptBlocks d c ++ rest := by simp [scriptBlocks_some some]
        exact ⟨⟨(d, c), by simp [own], part⟩, clear (r := (d, bytes.length))
          (((List.pairwise_cons.mp work1.apart).1 _ own).mono_right part)
          (((work1.away _ (List.mem_cons_of_mem _ own)).symm.mono
            (frame.scratch (by decide) _ (by simp))).mono_right part)⟩
    have object2 := object1.keeps effect.keeps
      (work1.owned (r := (sp + 80#64, 32)) ⟨S, by simp, objectPart⟩)
      (work1.owned (r := (d, bytes.length)) inner)
      (clear (r := (sp + 80#64, 32)) (away1.mono_right objectPart) scratch) gapInner
    have linked2 := ses.code work2
    have size2 := (site.kept 5 (by simp [calleeSaved])).trans size
    obtain ⟨pc2, top2, -, tls2, df2⟩ := site
    obtain ⟨pc2', r2, f2, m2, fs2⟩ := v
    dsimp only at *
    subst pc2 tls2
    have step : CheckedArrives p ⟨delete + 1328, r2, f2, m2, fs2⟩ (fun t => t.pc = delete + 1025 ∧
        t.fsBase = fs2 ∧ t.regs = r2 ∧ t.mem = m2) := by
      have ex := (linked2 .delete).2
      replace linked2 := (linked2 .delete).1
      simp only [Code.base, Code.image] at linked2 ex
      x86_block linked2 1025
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
    obtain ⟨-, t3, path3, pc3, tls3, regs3, mem3⟩ := step
    exact .code path3 (replace ses frame (news := news) (mem3 ▸ work2.fewer) (mem3 ▸ trail2) known
      (mem3 ▸ saved2) (mem3 ▸ args2 (16, script) (by simp [deleteArgs])) (mem3 ▸ object2)
      source.inside source.away pc3 tls3 (regs3 ▸ top2) (path3.direction.trans df2)
      (regs3 ▸ size2) user fun v d => next v d c)

end BtcLean.Impl.ISA.X86.CheckSig
