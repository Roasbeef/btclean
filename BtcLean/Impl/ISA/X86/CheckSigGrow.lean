import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.X86.CheckSigGrowCopy
import BtcLean.Impl.ISA.X86.CheckSigGrowFields
import BtcLean.Impl.ISA.X86.CheckSigStorage
import BtcLean.Impl.ISA.X86.Direction

/-!
  # prevector::change_capacity on x86-64

  Every growth of a script object goes through this function. The object
  keeps its contents and ends with a heap block of the requested size.

  Checked claims:
  * The same bytes are in the new block, for inline and external objects.
  * The old block is gone and all other storage is intact.
  * The caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp back data obj : Word} {mine : List (Word × Nat)}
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
    (same : ∀ q, q + 8 ≤ 40 → readLE heap (sp + 8#64 + BitVec.ofNat 64 q) 8 =
      readLE m (sp + 8#64 + BitVec.ofNat 64 q) 8) : GrowSaved heap sp g guard back := by
  have s0 := same 0 (by decide)
  have s1 := same 8 (by decide)
  have s2 := same 16 (by decide)
  have s3 := same 24 (by decide)
  have s4 := same 32 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at s0 s1 s2 s3 s4
  exact ⟨s0.trans h.guard, s1.trans h.rbx, s2.trans h.rbp, s3.trans h.r12, s4.trans h.back⟩

/-- The ranges that a call may change: the object, the stack below the
caller and the old block. -/
def growRanges (sp obj data : Word) (cap : Nat) : List (Word × Nat) :=
  (sp - BitVec.ofNat 64 4112, 4160) :: (obj, 32) :: scriptBlocks data cap

/-- The whole frame of the function, seen from the caller. -/
theorem growFrame (sp : Word) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, ∃ z ∈ [((18446744073709547504#64 : Word), 4160)],
      (o.1 - z.1).toNat + o.2 ≤ z.2) :
    ∀ q ∈ spots sp os, Part q (sp - BitVec.ofNat 64 4112, 4160) := by
  intro q mem
  obtain ⟨r, own, part⟩ := spots_parts fit q mem
  obtain rfl : r = (sp + 18446744073709547504#64, 4160) := by simpa [spots] using own
  rwa [BitVec.sub_eq_add_neg]

/-- An inline script moves to its first block. -/
private theorem growFirst (ses : Session p H lib S base fs) (frame : StackFrame S 4112 48 sp)
    (call : Calling (sp + 48#64) fs g m grow back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (work : HeapWork H S base u.mem mine (k + 1))
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4112, 4160) (obj, 32))
    (dst : u.regs 7 = obj) (want : u.regs 6 = word c) (large : 28 < c) (limit : c ≤ heapLimit)
    (short : bytes.length ≤ 28) (field : readLE u.mem (obj + 28#64) 4 = word bytes.length)
    (contents : ShaReply.argument u.mem obj (word bytes.length) = bytes)
    (next : ∀ v d, CallSite (sp + 48#64) fs g back v →
      Grown H S base u.mem v.mem mine (growRanges sp obj obj 0) k obj d c bytes →
      Served p lib post v) :
    Served p lib post u := by
  have small : c < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  have room := frame.room ses (by decide)
  have away := frame.guard ses
  have write : UserSpan p.writable obj 32 := span_part ses.write own (by norm_num)
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have link := call.link
  have top := call.top
  have canary := ses.canary work
  obtain ⟨pc, r, f, m1, tls⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 48#64 - 8 = sp + 40#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  obtain ⟨-, v, path, heap, call, count, keep, saved⟩ := growInline (f := f) (ses.code work) room
    top kept ses.tls away canary link dst want large small (read.field 28 4 (by decide))
    (gap.reads.field 28 4 (by norm_num)) field short
  have value : (word bytes.length).toNat = bytes.length := Counts.value (by omega)
  have back2 : (grow + 128).toNat < 2 ^ 47 := by decide
  have keepv := call.changes (os := [(8, 32), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  have workv := frame.changes work keepv (by decide)
  have frames : ∀ q ∈ spots sp [(8, 32), (18446744073709551608#64, 8)],
      Part q (sp - BitVec.ofNat 64 4112, 4160) := growFrame sp (by decide)
  have trailv : HeapTrail H [(sp - BitVec.ofNat 64 4112, 4160), (obj, 32)] m1 v.mem [] :=
    HeapTrail.start.changes keepv (frame.owned work (by decide)) fun q mem =>
      ⟨_, by simp, frames q mem⟩
  have savedv : GrowSaved v.mem sp g _ back := saved.after fun q fit => by
    rw [call.mem, linkSlot_eq]
    exact (StackReads.spot (os := [(18446744073709551608#64, 8)]) .refl _ (by decide)).read
      ((StackBlock.clearSpot sp 8 40 (by decide)).field q 8 fit)
  have clear {os : List (Word × Nat)} (inside : ∀ q ∈ spots sp os,
      Part q (sp - BitVec.ofNat 64 4112, 4160)) : Clear (spots sp os) obj bytes.length :=
    fun q mem i lt => (gap.mono (inside q mem)).reads i (lt_of_lt_of_le lt (by omega))
  have contentsv : ShaReply.argument v.mem obj (word bytes.length) = bytes :=
    (keepv.argument (value.symm ▸ clear frames)).trans contents
  refine .code path (request ses frame (by decide) (by decide) call (path.direction.trans df)
    back2 workv trailv ⟨_, List.mem_cons_self, ?_⟩ count (by omega) limit ?_)
  · rw [BitVec.sub_eq_add_neg]
    exact .offsets (by decide)
  intro v2 site grant work2 trail2
  have low : Part (callRange sp) (sp - BitVec.ofNat 64 4112, 4160) := by
    rw [BitVec.sub_eq_add_neg]
    exact .offsets (by decide)
  have saved2 : GrowSaved v2.mem sp g _ back := savedv.after fun q fit =>
    grant.keeps.read
      ((workv.owned (r := (sp + 8#64, 40)) ⟨S, List.mem_cons_self,
        frame.slot 8 40 (by decide)⟩).field q 8 fit)
      ((StackBlock.clearSpot (os := [(18446744073709547512#64, 4096)]) sp 8 40
        (by decide)).field q 8 fit)
  have ownv : H.Owned v.mem obj bytes.length :=
    (workv.owned (r := (obj, 32)) ⟨S, List.mem_cons_self, own⟩).head _ (by omega)
  have clear2 : Clear [callRange sp] obj bytes.length := fun q mem i lt =>
    (gap.mono (List.mem_singleton.mp mem ▸ low)).reads i (lt_of_lt_of_le lt (by omega))
  have contents2 : ShaReply.argument v2.mem obj (word bytes.length) = bytes :=
    (grant.keeps.argument (value.symm ▸ ownv) (value.symm ▸ clear2)).trans contentsv
  have usable := (work2.usable _ List.mem_cons_self).1
  have block : UserSpan p.writable (v2.regs 0) c :=
    ⟨usable.1, fun i lt => ⟨(usable.2 i lt).1, (usable.2 i lt).2.2⟩⟩
  obtain ⟨pc2, r2, f2, m2, tls2⟩ := v2
  obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
  dsimp only at *
  have apart2 : Apart (r2 0, c) (obj, 32) := (work2.away _ List.mem_cons_self).symm.mono own |>.symm
  have source2 := kept2 3 (by simp [calleeSaved])
  have size2 := kept2 12 (by simp [calleeSaved])
  simp only [growLive] at source2 size2
  obtain ⟨-, v3, path3, pc3, fs3, kept3, copied⟩ := growCopy (f := f2) (fs := tls2)
    (ses.code work2) rfl source2 size2 short grant.nonzero (read.head _ (by omega))
    (block.head _ (by omega)) (apart2.heads (by omega) (by omega))
  have inside3 : ∀ q ∈ [(r2 0, bytes.length)], ∃ b ∈ S :: (r2 0, c) :: mine, Part q b :=
    fun q mem => ⟨(r2 0, c), by simp, List.mem_singleton.mp mem ▸ .head (by omega)⟩
  have work3 := work2.changes copied.changes inside3
  have trail3 := trail2.changes copied.changes (fun q mem => work2.owned (inside3 q mem))
    fun q mem => ⟨(r2 0, c), by simp, List.mem_singleton.mp mem ▸ .head (by omega)⟩
  have contents3 := (copied.argument (by omega)).trans contents2
  obtain ⟨pc3', r3, f3, m3, tls3⟩ := v3
  obtain rfl : pc3' = grow + 173 := pc3
  obtain rfl : tls3 = tls2 := fs3
  dsimp only at *
  have keep3 (j : Nat) (mem : j ∈ calleeSaved) :
      r3 j = growLive g obj (word c) (word bytes.length) j :=
    (kept3 j (by simp [mem])).trans (kept2 j mem)
  obtain ⟨-, v4, path4, pc4, fs4, kept4, fields, block4⟩ := publishFirst (f := f3) (fs := tls3)
    (n := bytes.length) (ses.code work3) (kept3 0 (by simp)) (keep3 3 (by simp [calleeSaved]))
    (keep3 5 (by simp [calleeSaved])) (keep3 12 (by simp [calleeSaved])) (by omega) small write
  have inside4 : ∀ q ∈ [(obj, 32)], ∃ b ∈ S :: (r2 0, c) :: mine, Part q b :=
    fun q mem => ⟨S, by simp, List.mem_singleton.mp mem ▸ own⟩
  have work4 := work3.changes fields inside4
  have trail4 := trail3.changes fields (fun q mem => work3.owned (inside4 q mem))
    fun q mem => ⟨(obj, 32), by simp, List.mem_singleton.mp mem ▸ .refl⟩
  have contents4 := (fields.argument (len := word bytes.length) (a := r2 0)
    (value.symm ▸ .single (apart2.symm.heads le_rfl (by omega)))).trans contents3
  have saved4 : GrowSaved v4.mem sp g _ back := saved2.after fun q fit => by
    have slots : Part (sp + 8#64, 40) S := frame.slot 8 40 (by decide)
    have one := work2.away _ List.mem_cons_self
    have two : Apart (obj, 32) (sp + 8#64, 40) := gap.symm.mono_right (by
      rw [BitVec.sub_eq_add_neg]; exact .offsets (by decide))
    exact (fields.read ((Clear.single (two.heads le_rfl le_rfl)).field q 8 fit)).trans
      (copied.changes.read ((Clear.single
        ((one.mono_right slots).heads (by omega) le_rfl)).field q 8 fit))
  obtain ⟨pc4', r4, f4, m4, tls4⟩ := v4
  obtain rfl : pc4' = grow + 50 := pc4
  obtain rfl : tls4 = tls3 := fs4
  dsimp only at *
  have leave := growLeave (f := f4) (g := g) (obj := obj) (want := word c) (size := r4 12)
    (ses.code work4) room
    ((kept4 4 (by simp)).trans ((kept3 4 (by simp)).trans top2)) (calleeSaved_all.mpr
      ⟨(kept4 3 (by simp)).trans (keep3 3 (by simp [calleeSaved])),
        (kept4 5 (by simp)).trans (keep3 5 (by simp [calleeSaved])), rfl,
        (kept4 13 (by simp)).trans (keep3 13 (by simp [calleeSaved])),
        (kept4 14 (by simp)).trans (keep3 14 (by simp [calleeSaved])),
        (kept4 15 (by simp)).trans (keep3 15 (by simp [calleeSaved]))⟩) ses.tls
    (ses.canary work4) saved4 user
  obtain ⟨-, v5, path5, pc5, top5, kept5, fs5, mem5⟩ := leave
  refine .code path3 (.code path4 (.code path5 (next v5 (r2 0) ⟨pc5, top5, kept5, fs5, ?_⟩ ?_)))
  · exact path5.direction.trans (path4.direction.trans (path3.direction.trans df2))
  · rw [mem5]
    exact ⟨⟨.inr ⟨large, block4⟩, contents4⟩, work4, trail4⟩

/-- An external script gets a block of the new size. -/
private theorem growAgain (ses : Session p H lib S base fs) (frame : StackFrame S 4112 48 sp)
    (call : Calling (sp + 48#64) fs g m grow back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem ((data, cap) :: mine) (k + 1))
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4112, 4160) (obj, 32))
    (dst : u.regs 7 = obj) (want : u.regs 6 = word c) (large : 28 < c) (limit : c ≤ heapLimit)
    (block : ScriptBlock u.mem obj data cap n) (fits : n ≤ c)
    (contents : ShaReply.argument u.mem data (word n) = bytes) (len : bytes.length = n)
    (next : ∀ v d, CallSite (sp + 48#64) fs g back v →
      Grown H S base u.mem v.mem mine
        [(sp - BitVec.ofNat 64 4112, 4160), (obj, 32), (data, cap)] k obj d c bytes →
      Served p lib post v) :
    Served p lib post u := by
  have small : c < 2 ^ 31 := lt_of_le_of_lt limit (by decide)
  have room := frame.room ses (by decide)
  have away := frame.guard ses
  have write : UserSpan p.writable obj 32 := span_part ses.write own (by norm_num)
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have link := call.link
  have top := call.top
  have canary := ses.canary work
  have count : n < 2 ^ 31 := lt_of_le_of_lt block.fits block.small
  obtain ⟨pc, r, f, m1, tls⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 48#64 - 8 = sp + 40#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  obtain ⟨-, v, path, heap, call, arg, ask, keep, saved⟩ := growExternal (f := f) (ses.code work)
    room top kept ses.tls away canary link dst want large small (read.field 28 4 (by decide))
    (by simpa using read.field 0 8 (by decide)) (gap.reads.field 28 4 (by norm_num))
    (gap.heads le_rfl (by norm_num)) block.size (by omega) (by omega) block.ptr
  have value : (word n).toNat = n := Counts.value (by omega)
  have back2 : (grow + 98).toNat < 2 ^ 47 := by decide
  have keepv := call.changes (os := [(8, 32), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  have workv := frame.changes work keepv (by decide)
  have frames : ∀ q ∈ spots sp [(8, 32), (18446744073709551608#64, 8)],
      Part q (sp - BitVec.ofNat 64 4112, 4160) := growFrame sp (by decide)
  have trailv : HeapTrail H [(sp - BitVec.ofNat 64 4112, 4160), (obj, 32), (data, cap)] m1
      v.mem [] := HeapTrail.start.changes keepv (frame.owned work (by decide)) fun q mem =>
    ⟨_, by simp, frames q mem⟩
  have savedv : GrowSaved v.mem sp g _ back := saved.after fun q fit => by
    rw [call.mem, linkSlot_eq]
    exact (StackReads.spot (os := [(18446744073709551608#64, 8)]) .refl _ (by decide)).read
      ((StackBlock.clearSpot sp 8 40 (by decide)).field q 8 fit)
  have low : Part (callRange sp) (sp - BitVec.ofNat 64 4112, 4160) := by
    rw [BitVec.sub_eq_add_neg]
    exact .offsets (by decide)
  have apart : Apart (data, cap) S := work.away _ List.mem_cons_self
  have contentsv : ShaReply.argument v.mem data (word n) = bytes :=
    (keepv.argument (value.symm ▸ fun q mem => (apart.mono_right
      ((frames q mem).trans frame.inside)).symm.heads le_rfl block.fits)).trans contents
  have blockv := block.after keepv fun q mem => (gap.mono (frames q mem)).reads
  refine .code path (resize ses frame (by decide) (by decide) call (path.direction.trans df)
    back2 workv trailv ⟨_, List.mem_cons_self, low⟩ ⟨(data, cap), by simp, .refl⟩ arg ask
    (by omega) limit ?_)
  intro v2 site grant work2 trail2
  have objown : H.Owned v.mem obj 32 :=
    workv.owned (r := (obj, 32)) ⟨S, List.mem_cons_self, own⟩
  have objgap : Clear [(data, cap), callRange sp] obj 32 := List.forall_mem_cons.mpr
    ⟨(apart.mono_right own).reads, fun q mem => (gap.mono (List.mem_singleton.mp mem ▸ low)).reads⟩
  have size2 : readLE v2.mem (obj + 28#64) 4 = word (n + 29) :=
    (grant.keeps.read (objown.field 28 4 (by decide)) (objgap.field 28 4 (by decide))).trans
      blockv.size
  have saved2 : GrowSaved v2.mem sp g _ back := savedv.after fun q fit =>
    have slots : Part (sp + 8#64, 40) S := frame.slot 8 40 (by decide)
    grant.keeps.read
      ((workv.owned (r := (sp + 8#64, 40)) ⟨S, List.mem_cons_self, slots⟩).field q 8 fit)
      (Clear.field (List.forall_mem_cons.mpr ⟨(apart.mono_right slots).reads,
        StackBlock.clearSpot (os := [(18446744073709547512#64, 4096)]) sp 8 40 (by decide)⟩)
          q 8 fit)
  have contents2 : ShaReply.argument v2.mem (v2.regs 0) (word n) = bytes :=
    (grant.argument (value.symm ▸ block.fits) (value.symm ▸ fits)).trans contentsv
  obtain ⟨pc2, r2, f2, m2, tls2⟩ := v2
  obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
  dsimp only at *
  have source2 := kept2 3 (by simp [calleeSaved])
  have want2 := kept2 5 (by simp [calleeSaved])
  simp only [growLive] at source2 want2
  have apart2 : Apart (r2 0, c) (obj, 32) := (work2.away _ List.mem_cons_self).mono_right own
  obtain ⟨-, v4, path4, pc4, fs4, kept4, fields, block4⟩ := publishNext (f := f2) (fs := tls2)
    (ses.code work2) rfl grant.nonzero source2 want2 size2 fits small write
  have inside4 : ∀ q ∈ [(obj, 32)], ∃ b ∈ S :: (r2 0, c) :: mine, Part q b :=
    fun q mem => ⟨S, by simp, List.mem_singleton.mp mem ▸ own⟩
  have work4 := work2.changes fields inside4
  have trail4 := trail2.changes fields (fun q mem => work2.owned (inside4 q mem))
    fun q mem => ⟨(obj, 32), by simp, List.mem_singleton.mp mem ▸ .refl⟩
  have contents4 := (fields.argument (len := word n) (a := r2 0)
    (value.symm ▸ .single (apart2.symm.heads le_rfl fits))).trans contents2
  have saved4 : GrowSaved v4.mem sp g _ back := saved2.after fun q fit => by
    have two : Apart (obj, 32) (sp + 8#64, 40) := gap.symm.mono_right (by
      rw [BitVec.sub_eq_add_neg]; exact .offsets (by decide))
    exact fields.read ((Clear.single (two.heads le_rfl le_rfl)).field q 8 fit)
  obtain ⟨pc4', r4, f4, m4, tls4⟩ := v4
  obtain rfl : pc4' = grow + 50 := pc4
  obtain rfl : tls4 = tls2 := fs4
  dsimp only at *
  have leave := growLeave (f := f4) (g := g) (obj := obj) (want := word c)
    (size := word (n + 29)) (ses.code work4) room ((kept4 4 (by simp)).trans top2)
    (fun j mem => (kept4 j (List.mem_cons_of_mem _ mem)).trans (kept2 j mem)) ses.tls
    (ses.canary work4) saved4 user
  obtain ⟨-, v5, path5, pc5, top5, kept5, fs5, mem5⟩ := leave
  refine .code path4 (.code path5 (next v5 (r2 0) ⟨pc5, top5, kept5, fs5, ?_⟩ ?_))
  · exact path5.direction.trans (path4.direction.trans df2)
  · rw [mem5]
    subst len
    exact ⟨⟨.inr ⟨large, block4⟩, contents4⟩, work4, trail4⟩

/-- Growing keeps the script and replaces its storage. -/
theorem growScript (ses : Session p H lib S base fs) (frame : StackFrame S 4112 48 sp)
    (call : Calling (sp + 48#64) fs g m grow back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (scriptBlocks data cap ++ mine) (k + 1))
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4112, 4160) (obj, 32))
    (script : HeapScript u.mem obj data cap bytes)
    (dst : u.regs 7 = obj) (want : u.regs 6 = word c) (large : 28 < c) (limit : c ≤ heapLimit)
    (fits : bytes.length ≤ c)
    (next : ∀ v d, CallSite (sp + 48#64) fs g back v →
      Grown H S base u.mem v.mem mine (growRanges sp obj data cap) k obj d c bytes →
      Served p lib post v) :
    Served p lib post u := by
  rcases script.form with ⟨short, rfl, rfl, field⟩ | ⟨some, block⟩
  · exact growFirst ses frame call df user work own gap dst want large limit short field
      script.bytes next
  · rw [growRanges, scriptBlocks_some some] at *
    exact growAgain ses frame call df user work own gap dst want large limit block fits
      script.bytes rfl next

end BtcLean.Impl.ISA.X86.CheckSig
