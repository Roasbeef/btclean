import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.RV64.CoreGrowFields
import BtcLean.Impl.ISA.RV64.CoreTransfer

/-!
  # prevector::change_capacity on RV64

  Every growth of a script object goes through this function. The object
  keeps its contents and ends with a heap block of the requested size.

  Checked claims:
  * The same bytes are in the new block, for inline and external objects.
  * The old block is gone and all other storage is intact.
  * The caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open X86 (Counts.value)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell sp back data obj : Word} {mine : List (Word × Nat)}
  {k n c cap : Nat} {g : Nat → Word} {u : State} {post : State → Prop} {bytes : List UInt8}

/-- The storage after a script object has grown. -/
structure Grown (H : Heap (Data p)) (S : Word × Nat) (base before after : Memory)
    (mine rs : List (Word × Nat)) (k : Nat) (obj data : Word) (cap : Nat) (bytes : List UInt8) :
    Prop where
  /-- The object. -/
  script : HeapScript after obj data cap bytes
  /-- The storage in use. -/
  work : HeapWork H S base after ((data, cap) :: mine) k
  /-- The bound on the changes. -/
  trail : HeapTrail H rs before after [(data, cap)]

/-- The saved slots stay if all of their bytes do. -/
theorem GrowSaved.after {heap : Memory} {guard : Word} (h : GrowSaved m sp g guard back)
    (same : ∀ q, q + 8 ≤ 56 → readLE heap (sp + 8#64 + BitVec.ofNat 64 q) 8 =
      readLE m (sp + 8#64 + BitVec.ofNat 64 q) 8) : GrowSaved heap sp g guard back := by
  have s0 := same 0 (by decide)
  have s1 := same 8 (by decide)
  have s2 := same 16 (by decide)
  have s3 := same 24 (by decide)
  have s4 := same 32 (by decide)
  have s5 := same 40 (by decide)
  have s6 := same 48 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at s0 s1 s2 s3 s4 s5 s6
  exact ⟨s0.trans h.guard, s1.trans h.s4, s2.trans h.s3, s3.trans h.s2, s4.trans h.s1,
    s5.trans h.s0, s6.trans h.back⟩

/-- Storage calls that miss the slots keep them. -/
theorem GrowSaved.keeps {heap : Memory} {guard : Word} {rs : List (Word × Nat)}
    (h : GrowSaved m sp g guard back) (work : HeapWork H S base m mine k)
    (frame : StackFrame S 4096 64 sp) (keep : H.Keeps rs m heap)
    (gap : ∀ q ∈ rs, Apart q (sp + 8#64, 56)) : GrowSaved heap sp g guard back :=
  h.after fun q fit => keep.read
    ((work.owned (r := (sp + 8#64, 56)) ⟨S, List.mem_cons_self,
      frame.slot 8 56 (by decide)⟩).field q 8 fit)
    ((Clear.apart (r := (sp + 8#64, 56)) gap).field q 8 fit)

/-- The ranges that a call may change: the object, the stack below the
caller and the old block. -/
def growRanges (sp obj data : Word) (cap : Nat) : List (Word × Nat) :=
  (sp - BitVec.ofNat 64 4096, 4160) :: (obj, 32) :: scriptBlocks data cap

/-- The whole frame of the function, seen from the caller. -/
theorem growFrame (sp : Word) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, ∃ z ∈ [((18446744073709547520#64 : Word), 4160)],
      (o.1 - z.1).toNat + o.2 ≤ z.2) :
    ∀ q ∈ spots sp os, Part q (sp - BitVec.ofNat 64 4096, 4160) := by
  intro q mem
  obtain ⟨r, own, part⟩ := spots_parts fit q mem
  obtain rfl : r = (sp + 18446744073709547520#64, 4160) := by simpa [spots] using own
  rwa [callStack_eq]

/-- The stack of a storage call lies in the frame. -/
theorem growCall (sp : Word) : Part (callRange sp) (sp - BitVec.ofNat 64 4096, 4160) := by
  rw [callStack_eq]
  exact .offsets (by decide)

/-- The saved slots lie in the frame. -/
theorem growSlots (sp : Word) :
    Part (sp + 8#64, 56) (sp - BitVec.ofNat 64 4096, 4160) := by
  rw [callStack_eq]
  exact .offsets (by decide)

/-- The stack of a storage call misses the saved slots. -/
theorem growClear (sp : Word) : Apart (callRange sp) (sp + 8#64, 56) :=
  apart_offsets (by decide)

/-- The end of both paths: the object is published and the frame removed. -/
private theorem growEnd {new want size block : Word} {start : Memory} {rs : List (Word × Nat)}
    {r : Nat → Word} (ses : Session p H lib S base cell) (frame : StackFrame S 4096 64 sp)
    (work : HeapWork H S base m ((new, c) :: mine) k)
    (trail : HeapTrail H rs start m [(new, c)]) (own : Part (obj, 32) S)
    (gap : Apart (sp - BitVec.ofNat 64 4096, 4160) (obj, 32)) (listed : (obj, 32) ∈ rs)
    (contents : ShaReply.argument m new (word bytes.length) = bytes)
    (fits : bytes.length ≤ c) (large : 28 < c) (small : c < 2 ^ 31) {t : State}
    (top : r 2 = sp) (kept : ∀ j ∈ saved, r j = growLive g obj want size cell block j)
    (slots : GrowSaved m sp g (readLE base cell 8) back) (even : back.toNat % 2 = 0)
    (at_ : t.pc = grow + 46) (regs : t.regs = r) (fields : Changes [(obj, 32)] m t.mem)
    (object : ScriptBlock t.mem obj new c bytes.length)
    (next : ∀ v d, CallSite (sp + 64#64) g back v →
      Grown H S base start v.mem mine rs k obj d c bytes → Served p lib post v) :
    Served p lib post t := by
  have inside : ∀ q ∈ [(obj, 32)], ∃ b ∈ S :: (new, c) :: mine, Part q b :=
    fun q mem => ⟨S, by simp, List.mem_singleton.mp mem ▸ own⟩
  have work4 := work.changes fields inside
  have trail4 := trail.changes fields (fun q mem => work.owned (inside q mem))
    fun q mem => ⟨(obj, 32), List.mem_append_left _ listed, List.mem_singleton.mp mem ▸ .refl⟩
  have apart : Apart (new, c) (obj, 32) := (work.away _ List.mem_cons_self).mono_right own
  have value : (word bytes.length).toNat = bytes.length := Counts.value (by omega)
  have contents4 := (fields.argument (len := word bytes.length) (a := new)
    (value.symm ▸ .single (apart.symm.heads le_rfl fits))).trans contents
  have slots4 := slots.keeps work frame (.changes fields fun q mem => work.owned (inside q mem))
    fun q mem => List.mem_singleton.mp mem ▸ (gap.mono (growSlots sp)).symm
  obtain ⟨pc, r2, m4⟩ := t
  obtain rfl : pc = _ := at_
  obtain rfl : r2 = r := regs
  obtain ⟨v, path, pc, top5, kept5, mem5⟩ := growLeave (ses.code work4) (frame.room ses) top kept
    (frame.seen ses work4) slots4 even
  refine .code path (next v new ⟨pc, top5, kept5⟩ ?_)
  rw [mem5]
  exact ⟨⟨.inr ⟨large, object⟩, contents4⟩, work4, trail4⟩

/-- An inline script moves to its first block. -/
private theorem growFirst (ses : Session p H lib S base cell) (frame : StackFrame S 4096 64 sp)
    (call : Calling (sp + 64#64) g m grow back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine (k + 1)) (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4096, 4160) (obj, 32))
    (dst : u.regs 10 = obj) (want : u.regs 11 = word c) (large : 28 < c) (limit : c ≤ heapLimit)
    (short : bytes.length ≤ 28) (field : readLE u.mem (obj + 28#64) 4 = word bytes.length)
    (contents : ShaReply.argument u.mem obj (word bytes.length) = bytes)
    (next : ∀ v d, CallSite (sp + 64#64) g back v →
      Grown H S base u.mem v.mem mine (growRanges sp obj obj 0) k obj d c bytes →
      Served p lib post v) :
    Served p lib post u := by
  have small : c < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  obtain ⟨read, write⟩ := ses.stack own
  have value : (word bytes.length).toNat = bytes.length := Counts.value (by omega)
  have headObj : Part (obj, bytes.length) (obj, 32) := .head (by omega)
  have code := ses.code work
  have seen := frame.seen ses work
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  obtain ⟨v, path, heap, call, count, keep, slots⟩ := growInline code (frame.room ses) top kept
    link seen dst want large small (field_access read align 28#64 4 (by decide) (by decide))
    (gap.reads.field 28 4 (by norm_num)) field short
  obtain rfl : v.mem = heap := call.mem
  have fit : ∀ o ∈ [((8 : Word), 56)], (o.1 + BitVec.ofNat 64 4096).toNat + o.2 ≤ 4096 + 64 := by
    decide
  have workv := frame.changes work keep fit
  have frames := growFrame sp (os := [(8, 56)]) (by decide)
  have trailv : HeapTrail H (growRanges sp obj obj 0) m1 v.mem [] :=
    HeapTrail.start.changes keep (frame.owned work fit) fun q mem =>
      ⟨_, by simp [growRanges], frames q mem⟩
  have contentsv : ShaReply.argument v.mem obj (word bytes.length) = bytes :=
    (keep.argument (value.symm ▸ Clear.apart (r := (obj, bytes.length)) fun q mem =>
      (gap.mono (frames q mem)).mono_right headObj)).trans contents
  have scratch : ∃ r ∈ growRanges sp obj obj 0, Part (callRange sp) r :=
    ⟨_, List.mem_cons_self, growCall sp⟩
  refine .code path (request ses frame (by decide) call (by decide) workv trailv scratch count
    (by omega) limit fun v2 site grant work2 trail2 => ?_)
  have slots2 := slots.keeps workv frame grant.keeps
    (fun q mem => List.mem_singleton.mp mem ▸ growClear sp)
  have contents2 : ShaReply.argument v2.mem obj (word bytes.length) = bytes :=
    (grant.keeps.argument (value.symm ▸
      workv.owned (r := (obj, bytes.length)) ⟨S, List.mem_cons_self, headObj.trans own⟩)
      (value.symm ▸ Clear.apart (r := (obj, bytes.length)) fun q mem =>
        List.mem_singleton.mp mem ▸ (gap.mono (growCall sp)).mono_right headObj)).trans contentsv
  have code2 := ses.code work2
  obtain ⟨pc2, r2, m2⟩ := v2
  obtain ⟨rfl, top2, kept2⟩ := site
  dsimp only at *
  have nonzero := grant.nonzero
  have apart2 : Apart (r2 10, c) S := work2.away _ List.mem_cons_self
  obtain ⟨w, path3, call3, dst3, src3, count3⟩ := growCopy code2 top2 kept2 short nonzero
  have mem3 : w.mem = m2 := call3.mem
  rw [← mem3] at work2 trail2 contents2 slots2
  have headNew : Part (r2 10, bytes.length) (r2 10, c) := .head (by omega)
  refine .code path3 (transfer ses frame (by decide) call3 (by decide)
    (.inr ⟨rfl, (apart2.mono headNew).mono_right (headObj.trans own)⟩) work2 trail2 scratch dst3
    src3 count3 (by omega) (span_head read (by omega)) ((gap.mono (growCall sp)).mono_right headObj)
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, headNew⟩
    ((apart2.mono headNew).mono_right ((growCall sp).trans frame.inside)).symm
    ⟨_, List.mem_append_right _ List.mem_cons_self, headNew⟩
    fun v4 site keep4 same _ work4 trail4 => ?_)
  have contents4 := (moved_argument (by omega) same).trans contents2
  have slots4 := slots2.keeps work2 frame (.changes keep4 fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact work2.owned ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, headNew⟩
      · exact work2.owned ⟨S, List.mem_cons_self, (growCall sp).trans frame.inside⟩)
    fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact (apart2.mono headNew).mono_right ((growSlots sp).trans frame.inside)
      · exact growClear sp
  have code4 := ses.code work4
  obtain ⟨pc4, r4, m4⟩ := v4
  obtain ⟨rfl, top4, kept4⟩ := site
  dsimp only at *
  obtain ⟨t, path5, pc5, regs5, fields, object⟩ := publishFirst (n := bytes.length) code4
    (kept4 20 (by simp [saved])) (kept4 8 (by simp [saved])) (kept4 9 (by simp [saved]))
    (kept4 18 (by simp [saved])) (by omega) small write align
  exact .code path5 (growEnd ses frame work4 trail4 own gap (by simp [growRanges]) contents4
    (by omega) large small top4 kept4 slots4 even pc5 regs5 fields object next)

/-- An external script gets a block of the new size. -/
private theorem growAgain (ses : Session p H lib S base cell) (frame : StackFrame S 4096 64 sp)
    (call : Calling (sp + 64#64) g m grow back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem ((data, cap) :: mine) (k + 1)) (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4096, 4160) (obj, 32))
    (dst : u.regs 10 = obj) (want : u.regs 11 = word c) (large : 28 < c) (limit : c ≤ heapLimit)
    (block : ScriptBlock u.mem obj data cap bytes.length) (fits : bytes.length ≤ c)
    (contents : ShaReply.argument u.mem data (word bytes.length) = bytes)
    (next : ∀ v d, CallSite (sp + 64#64) g back v →
      Grown H S base u.mem v.mem mine
        [(sp - BitVec.ofNat 64 4096, 4160), (obj, 32), (data, cap)] k obj d c bytes →
      Served p lib post v) :
    Served p lib post u := by
  have small : c < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  obtain ⟨read, write⟩ := ses.stack own
  have count : bytes.length < 2 ^ 30 := lt_of_le_of_lt fits (lt_of_le_of_lt limit (by decide))
  have value : (word bytes.length).toNat = bytes.length := Counts.value (by omega)
  have code := ses.code work
  have seen := frame.seen ses work
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  obtain ⟨v, path, heap, call, arg, ask, keep, slots⟩ := growExternal code (frame.room ses) top
    kept link seen dst want large small (field_access read align 28#64 4 (by decide) (by decide))
    (first_access read align 8 (by decide) (by decide)) (gap.reads.field 28 4 (by norm_num))
    (gap.heads le_rfl (by norm_num)) block.size (by omega) (by omega) block.ptr
  obtain rfl : v.mem = heap := call.mem
  have fit : ∀ o ∈ [((8 : Word), 56)], (o.1 + BitVec.ofNat 64 4096).toNat + o.2 ≤ 4096 + 64 := by
    decide
  have workv := frame.changes work keep fit
  have frames := growFrame sp (os := [(8, 56)]) (by decide)
  have trailv : HeapTrail H [(sp - BitVec.ofNat 64 4096, 4160), (obj, 32), (data, cap)] m1
      v.mem [] := HeapTrail.start.changes keep (frame.owned work fit) fun q mem =>
    ⟨_, by simp, frames q mem⟩
  have apart : Apart (data, cap) S := work.away _ List.mem_cons_self
  have contentsv : ShaReply.argument v.mem data (word bytes.length) = bytes :=
    (keep.argument (value.symm ▸ fun q mem => (apart.mono_right
      ((frames q mem).trans frame.inside)).symm.heads le_rfl block.fits)).trans contents
  have blockv := block.after keep fun q mem => (gap.mono (frames q mem)).reads
  refine .code path (resize ses frame (by decide) call (by decide) workv trailv
    ⟨_, List.mem_cons_self, growCall sp⟩ ⟨(data, cap), by simp, .refl⟩ arg ask
    (by omega) limit fun v2 site grant work2 trail2 => ?_)
  have objown : H.Owned v.mem obj 32 :=
    workv.owned (r := (obj, 32)) ⟨S, List.mem_cons_self, own⟩
  have objgap : Clear [(data, cap), callRange sp] obj 32 := List.forall_mem_cons.mpr
    ⟨(apart.mono_right own).reads, fun q mem =>
      (gap.mono (List.mem_singleton.mp mem ▸ growCall sp)).reads⟩
  have size2 : readLE v2.mem (obj + 28#64) 4 = word (bytes.length + 29) :=
    (grant.keeps.read (objown.field 28 4 (by decide)) (objgap.field 28 4 (by decide))).trans
      blockv.size
  have slots2 := slots.keeps workv frame grant.keeps (List.forall_mem_cons.mpr
    ⟨apart.mono_right ((growSlots sp).trans frame.inside), fun q mem =>
      List.mem_singleton.mp mem ▸ growClear sp⟩)
  have contents2 : ShaReply.argument v2.mem (v2.regs 10) (word bytes.length) = bytes :=
    (grant.argument (value.symm ▸ block.fits) (value.symm ▸ fits)).trans contentsv
  have nonzero := grant.nonzero
  have code2 := ses.code work2
  obtain ⟨pc2, r2, m2⟩ := v2
  obtain ⟨rfl, top2, kept2⟩ := site
  dsimp only at *
  obtain ⟨t, path5, pc5, regs5, fields, object⟩ := publishNext code2 rfl nonzero
    (kept2 8 (by simp [saved])) (kept2 9 (by simp [saved])) size2 fits small write align
  exact .code path5 (growEnd ses frame work2 trail2 own gap (by simp) contents2 fits large small
    top2 kept2 slots2 even pc5 regs5 fields object next)

/-- Growing keeps the script and replaces its storage. -/
theorem growScript (ses : Session p H lib S base cell) (frame : StackFrame S 4096 64 sp)
    (call : Calling (sp + 64#64) g m grow back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem (scriptBlocks data cap ++ mine) (k + 1))
    (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4096, 4160) (obj, 32))
    (script : HeapScript u.mem obj data cap bytes)
    (dst : u.regs 10 = obj) (want : u.regs 11 = word c) (large : 28 < c) (limit : c ≤ heapLimit)
    (fits : bytes.length ≤ c)
    (next : ∀ v d, CallSite (sp + 64#64) g back v →
      Grown H S base u.mem v.mem mine (growRanges sp obj data cap) k obj d c bytes →
      Served p lib post v) :
    Served p lib post u := by
  rcases script.form with ⟨short, rfl, rfl, field⟩ | ⟨some, block⟩
  · exact growFirst ses frame call even work align own gap dst want large limit short field
      script.bytes next
  · rw [growRanges, scriptBlocks_some some] at *
    exact growAgain ses frame call even work align own gap dst want large limit block fits
      script.bytes next

end BtcLean.Impl.ISA.RV64.CoreSpend
