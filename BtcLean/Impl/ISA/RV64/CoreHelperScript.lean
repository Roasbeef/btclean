import BtcLean.Impl.ISA.RV64.CoreDelete
import BtcLean.Impl.ISA.RV64.CoreHelperBody
import BtcLean.Impl.ISA.RV64.CoreHelperMemory
import BtcLean.Impl.ISA.RV64.CorePush
import BtcLean.Impl.ISA.Spend.CheckSigRule

/-!
  # The script code that RV64 EvalChecksig commits to

  A legacy script loses every push of the checked signature. The witness
  version zero script is used as it is. Both paths meet at +484.

  Checked claims:
  * The script object holds the reference script code of the version.
  * The helper's record survives, and the pushed signature is freed.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {data ptr : Word} {mine : List (Word × Nat)} {k cap : Nat} {E : HelperCall}
  {q : Nat → Word} {u : State} {post : State → Prop} {code sig : List UInt8}

/-- After a call the arguments are still in their registers. -/
theorem HelperHold.back {pc : Word} {v : State} (h : HelperHold E q)
    (site : CallSite E.sp q pc v) : HelperHold E v.regs :=
  h.same fun j mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact site.top.trans h.all.1.symm
    · exact site.kept j mem

/-- After the pushed signature has been used, its block is freed. -/
private theorem dropPush {d : Word} {c : Nat} {pat : List UInt8}
    (ses : Session p H lib S base E.cell) (frame : StackFrame S 65536 240 E.sp)
    (h : HelperMemory H S base (scriptBlocks d c ++ mine) k E data cap code u.mem)
    (pushed : HeapScript u.mem (E.sp + 88#64) d c pat) (short : pat.length < 2 ^ 30)
    (pc : u.pc = helperEntry + 396) (hold : HelperHold E u.regs)
    (next : ∀ v, v.pc = helperEntry + 484 → HelperHold E v.regs →
      HelperMemory H S base mine k E data cap code v.mem → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses
  have count {v : State} {o : Word} (at_ : o = 406 ∨ o = 604) (pc : v.pc = helperEntry + o)
      (hold : HelperHold E v.regs) (h : HelperMemory H S base mine k E data cap code v.mem) :
      Served p lib post v := by
    obtain ⟨pc0, r, m0⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨t, path, pc, regs, mem⟩ := bodyCount (ses.code h.work) hold at_
    exact .code path (next t pc (hold.keep regs) (mem ▸ h))
  have field := pushed.field
  rw [BitVec.add_assoc] at field
  have form := pushed.form
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, mem, hold1, state⟩ := bodyDrop (data := d) (ses.code h.work) room hold field
    (fun none => by
      rcases form with ⟨le, -⟩ | ⟨some, -⟩
      · exact le
      · omega) short
    (fun some => by
      rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
      · exact absurd none some
      · exact block.ptr)
  by_cases none : c = 0
  · rw [ite_eq_left none] at state
    subst none
    exact .code path (count (.inl rfl) state hold1 (mem ▸ h))
  rw [ite_eq_right none] at state
  obtain ⟨pc1, link, block⟩ := state
  rw [← mem] at h
  have blocks : scriptBlocks d c = [(d, c)] := ite_eq_right none
  have work1 := h.work.perm (rest := (d, c) :: (scriptBlocks data cap ++ mine))
    (by rw [blocks]; exact List.perm_middle)
  have call : Calling E.sp t.regs t.mem HeapService.free.base (helperEntry + 604) t :=
    ⟨pc1, rfl, link, hold1.all.1, fun _ _ => rfl⟩
  refine .code path (giveBack ses frame (by decide) call (by decide)
    work1 (rs := [callRange E.sp, (d, c)]) .start ⟨callRange E.sp, by simp, .refl⟩
      ⟨(d, c), by simp, .refl⟩ block fun v site effect work2 _ => ?_)
  refine count (.inr rfl) site.pc (hold1.back site)
    (h.after frame effect.keeps (fun r mem => ?_) work2)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have away := work1.away _ List.mem_cons_self
    exact ⟨away.mono_right (frame.slot _ _ (by decide)),
      away.mono_right (frame.slot _ _ (by decide)), fun b mem =>
        (List.pairwise_cons.mp work1.apart).1 b (List.mem_append_left _ mem)⟩
  · exact h.beside frame _ _ (by decide) (by decide) (by decide)

/-- From the copied script to the script code of the signature version. -/
theorem scriptCode (ses : Session p H lib S base E.cell) (frame : StackFrame S 65536 240 E.sp)
    (h : HelperMemory H S base mine (k + 19) E data cap code u.mem)
    (pc : u.pc = helperEntry + 366) (hold : HelperHold E u.regs)
    (operand : Operand p H S base E.sig ptr sig) (small : sig.length ≤ 520)
    (limit : slack code.length ≤ heapLimit)
    (next : ∀ v d c, v.pc = helperEntry + 484 → HelperHold E v.regs →
      HelperMemory H S base mine k E d c (Script.ecdsaScriptCode E.version code sig) v.mem →
      Served p lib post v) : Served p lib post u := by
  have linked := ses.code h.work
  have room := frame.room ses
  obtain ⟨pc0, r, m0⟩ := u
  dsimp only at *
  subst pc
  by_cases legacy : E.version = .base
  · simp only [Script.ecdsaScriptCode, legacy, ↓reduceIte] at next
    obtain ⟨t, path, call, one, two, keep, field⟩ := bodyPush linked room hold legacy
    have h1 := h.stores frame keep (by decide) (by decide) (by decide)
    have empty : HeapScript t.mem (E.sp + 88#64) (E.sp + 88#64) 0 [] := by
      refine ⟨.inl ⟨by decide, rfl, rfl, ?_⟩, rfl⟩
      rw [BitVec.add_assoc]
      exact field
    have object : Part (E.sp + 88#64, 32) S := frame.slot 88 32 (by decide)
    have split (n : Word) : E.sp - n + n = E.sp := BitVec.sub_add_cancel E.sp n
    have inner : StackFrame S 4224 128 (E.sp - 128#64) :=
      frame.callee (split 128#64).symm (by decide) (by decide) (by decide)
    have low : E.sp - 128#64 - BitVec.ofNat 64 4224 + BitVec.ofNat 64 4352 = E.sp := by
      rw [BitVec.sub_sub]; exact split _
    have even (o : Word) (e : o.toNat % 8 = 0) : (E.sp + o).toNat % 8 = 0 :=
      room.even o 8 ⟨by decide, e⟩
    rw [← split 128#64] at call
    refine .code path (pushSignature ses inner call (by decide) h1.work (even _ (by decide)) object
      (apart_under low (by decide) (by decide)) empty operand (by omega) one two
      fun v d c site ret ext => ?_)
    rw [split] at site
    have h2 := h1.after (more := scriptBlocks d c ++ mine) frame ext.trail.keeps (fun r mem => by
      simp only [pushRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact h1.below frame low (by decide)
      · exact h1.beside frame _ _ (by decide) (by decide) (by decide))
      (ext.work.perm (List.perm_append_comm_assoc _ _ _))
    have pushed := ext.script
    have linked2 := ses.code h2.work
    clear ext
    have hold2 := hold.back site
    obtain ⟨pc2, r2, m2⟩ := v
    obtain ⟨rfl, -, -⟩ := site
    dsimp only at *
    obtain ⟨w, path2, call2, one2, two2⟩ := bodyDelete linked2 hold2
    have mem2 := call2.mem
    have blocks : ∀ b ∈ scriptBlocks d c, b ∈ scriptBlocks data cap ++ (scriptBlocks d c ++ mine) :=
      fun b mem => List.mem_append_right _ (List.mem_append_left _ mem)
    rw [← mem2] at h2 pushed
    have inner2 : StackFrame S 4096 224 (E.sp - 224#64) :=
      frame.callee (split 224#64).symm (by decide) (by decide) (by decide)
    have low2 : E.sp - 224#64 - BitVec.ofNat 64 4096 + BitVec.ofNat 64 4320 = E.sp := by
      rw [BitVec.sub_sub]; exact split _
    have object2 : Part (E.sp + 56#64, 32) S := frame.slot 56 32 (by decide)
    have short : (Script.pushEncoding sig).length < 2 ^ 30 ∧
        0 < (Script.pushEncoding sig).length := by
      unfold Script.pushEncoding
      grind
    rw [← split 224#64] at call2
    refine .code path2 (deletePattern ses inner2 call2 (by decide) h2.work h2.script object2
      (apart_under low2 (by decide) (by decide)) (even _ (by decide)) pushed object
      (apart_under low2 (by decide) (by decide)) (even _ (by decide))
      (fun b mem => List.mem_append_left _ mem) short.2 short.1 limit
      one2 (two2.trans ret) fun v d' c' site ext => ?_)
    rw [split] at site
    have apart := h2.work.apart
    have ranges (r : Word × Nat) (mem : r ∈ deleteRanges (E.sp - 224#64) (E.sp + 56#64) data cap)
        (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 240)
        (small : o.toNat + n ≤ 2 ^ 63) (clear : Apart (E.sp + 56#64, 32) (E.sp + o, n)) :
        Apart r (E.sp + o, n) := by
      simp only [deleteRanges, List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · exact apart_under low2 (by decide) small
      · exact clear
      · exact (h2.work.away r (List.mem_append_left _ mem)).mono_right (frame.slot o n fit)
    have clear (o z : Word) (n j : Nat) (one : n ≤ (z - o).toNat)
        (two : (z - o).toNat + j ≤ 2 ^ 64) : Apart (E.sp + o, n) (E.sp + z, j) := by
      have := Apart.behind (a := E.sp + o) (n := j) (k := n) (z - o) one two
      rw [BitVec.add_assoc, BitVec.add_comm o, BitVec.sub_add_cancel] at this
      exact this.symm
    have saved := h2.keeps frame ext.trail.keeps (Clear.apart (r := (E.sp + 120#64, 120))
      fun r mem => ranges r mem _ _ (by decide) (by decide)
        (clear _ _ _ _ (by decide) (by decide)))
    have pushed4 := script_keeps h2.work pushed object blocks ext.trail.keeps
      (fun r mem => ranges r mem _ _ (by decide) (by decide)
        (clear _ _ _ _ (by decide) (by decide))) (fun r mem b own => by
        simp only [deleteRanges, List.mem_cons] at mem
        rcases mem with rfl | rfl | mem
        · exact ((h2.work.away b (blocks b own)).mono_right inner2.inside).symm
        · exact ((h2.work.away b (blocks b own)).mono_right object2).symm
        · exact (List.pairwise_append.mp apart).2.2 r mem b (List.mem_append_left _ own))
    exact dropPush ses frame ⟨ext.work, ext.script, saved⟩ pushed4 short.1 site.pc
      (hold2.back site) fun v => next v d' c'
  · simp only [Script.ecdsaScriptCode, legacy, ↓reduceIte] at next
    obtain ⟨t, path, pc, regs, mem⟩ := bodyVersion linked hold legacy
    exact .code path (next t data cap pc (regs ▸ hold) (mem ▸ ⟨h.work.fewer, h.script, h.saved⟩))

end BtcLean.Impl.ISA.RV64.CoreSpend
