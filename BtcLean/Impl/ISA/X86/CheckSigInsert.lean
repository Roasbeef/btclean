import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.CheckSigGrow
import BtcLean.Impl.ISA.X86.CheckSigInsertTail

/-!
  # Appending one byte to a script on x86-64

  The signature push and the deletion both build scripts byte by byte.
  This is the whole prevector::insert call at the end of a script.

  Checked claims:
  * The object ends with the old bytes followed by the new one.
  * It grows at most once, by half of its size.
  * Nothing else in use changes, and the caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp back data obj src : Word} {mine rs : List (Word × Nat)}
  {k cap : Nat} {g : Nat → Word} {u : State} {post : State → Prop} {bytes : List UInt8}
  {b : UInt8}

/-- The storage after a script object has changed. It may have a new
block. -/
structure Extended (H : Heap (Data p)) (S : Word × Nat) (base before after : Memory)
    (mine rs : List (Word × Nat)) (k : Nat) (obj data : Word) (cap : Nat) (bytes : List UInt8) :
    Prop where
  /-- The object. -/
  script : HeapScript after obj data cap bytes
  /-- The storage in use. -/
  work : HeapWork H S base after (scriptBlocks data cap ++ mine) k
  /-- The bound on the changes. -/
  trail : HeapTrail H rs before after (scriptBlocks data cap)

/-- The ranges that the call may change: its stack, the object and the
old block. -/
def insertRanges (sp obj data : Word) (cap : Nat) : List (Word × Nat) :=
  (sp - BitVec.ofNat 64 4160, 4224) :: (obj, 32) :: scriptBlocks data cap

/-- The byte to append, as the caller holds it. -/
structure SourceByte (p : Permissions) (H : Heap (Data p)) (m : Memory) (rs : List (Word × Nat))
    (src : Word) (b : UInt8) : Prop where
  /-- It can be read. -/
  read : UserSpan p.readable src 1
  /-- It is in use. -/
  own : H.Owned m src 1
  /-- The call does not change it. -/
  gap : ∀ r ∈ rs, Apart r (src, 1)
  /-- Its value. -/
  value : m src = b.toBitVec

/-- The whole frame of the call, seen from the caller. -/
theorem insertFrame (sp : Word) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, ∃ z ∈ [((18446744073709547456#64 : Word), 4224)],
      (o.1 - z.1).toNat + o.2 ≤ z.2) :
    ∀ q ∈ spots sp os, Part q (sp - BitVec.ofNat 64 4160, 4224) := by
  intro q mem
  obtain ⟨r, own, part⟩ := spots_parts fit q mem
  obtain rfl : r = (sp + 18446744073709547456#64, 4224) := by simpa [spots] using own
  rwa [BitVec.sub_eq_add_neg]

/-- The insertion from +59 on. -/
private theorem insertTail {t : State} {start : Memory} {news : List (Word × Nat)}
    {old : List (Word × Nat)}
    (ses : Session p H lib S base fs) (frame : StackFrame S 4160 64 sp)
    (work : HeapWork H S base t.mem (scriptBlocks data cap ++ mine) k)
    (trail : HeapTrail H ((sp - BitVec.ofNat 64 4160, 4224) :: (obj, 32) :: old) start t.mem news)
    (known : ∀ r ∈ scriptBlocks data cap, r ∈ old ++ news)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript t.mem obj data cap bytes)
    (fits : ScriptFits cap (bytes.length + 1))
    (byte : SourceByte p H start ((sp - BitVec.ofNat 64 4160, 4224) :: (obj, 32) :: old) src b)
    (pc : t.pc = insert + 59) (top : t.regs 4 = sp) (tls : t.fsBase = fs)
    (df : t.directionFlag = false) (live : InsertLive t.regs g obj src bytes.length)
    (place : t.regs 13 = data + word bytes.length) (length : t.regs 2 = word bytes.length)
    (saved : Slots t.mem sp (insertSaved g (readLE base (fs + 40#64) 8) back))
    (user : back.toNat < 2 ^ 47)
    (next : ∀ v, CallSite (sp + 64#64) fs g back v →
      HeapScript v.mem obj data cap (bytes ++ [b]) →
      HeapWork H S base v.mem (scriptBlocks data cap ++ mine) k →
      HeapTrail H ((sp - BitVec.ofNat 64 4160, 4224) :: (obj, 32) :: old) start v.mem news →
      Served p lib post v) :
    Served p lib post t := by
  have room := frame.room ses (by decide)
  have write : UserSpan p.writable obj 32 := span_part ses.write own (by norm_num)
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have back1 : (insert + 73).toNat < 2 ^ 47 := by decide
  obtain ⟨pc0, r, f, m0, tls0⟩ := t
  dsimp only at *
  subst pc tls
  obtain ⟨-, t1, path1, call, zero, regs1⟩ := insertShift (f := f) (fs := tls0) (ses.code work)
    room top live.index length
  have link := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  have work1 := frame.changes work link (by decide)
  have trail1 := trail.changes link (frame.owned work (by decide)) fun q mem =>
    ⟨_, by simp, insertFrame sp (by decide) q mem⟩
  refine .code path1 (slide ses frame (by decide) (by decide) call (path1.direction.trans df)
    back1 work1 trail1 ⟨_, List.mem_cons_self, ?_⟩ zero ?_)
  · rw [BitVec.sub_eq_add_neg]
    exact .offsets (by decide)
  intro t2 site low _ work2 trail2
  have c02 : Changes (spots sp [(18446744073709547512#64, 4104)]) m0 t2.mem :=
    (StackBlock.spots_cover link (by decide)).trans
      (StackBlock.spots_cover (os := [(18446744073709547512#64, 4096)]) low (by decide))
  have part02 := insertFrame sp (os := [(18446744073709547512#64, 4104)]) (by decide)
  have blocks (r) (mem : r ∈ scriptBlocks data cap) : Apart r S :=
    work.away r (List.mem_append_left _ mem)
  have count : (word bytes.length).toNat = bytes.length := by
    have := script.short
    exact Counts.value (by omega)
  have script2 : HeapScript t2.mem obj data cap bytes := by
    refine script.after c02 (fun q mem => (gap.mono (part02 q mem)).reads) fun q mem => ?_
    rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
    · exact (gap.mono (part02 q mem)).heads le_rfl (by omega)
    · exact ((blocks (data, cap) (by simp [scriptBlocks_some some])).mono_right
        ((part02 q mem).trans frame.inside)).symm.heads le_rfl block.fits
  have saved2 : Slots t2.mem sp _ := saved.changes c02 (lo := 8) (n := 56)
    (StackBlock.clearSpot sp 8 56 (by decide)) (by simp [insertSaved])
  obtain ⟨q, mem, part⟩ := script2.next_part fits
  have slotOwn : ∃ r ∈ S :: (scriptBlocks data cap ++ mine),
      Part (nextSlot data bytes.length) r := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨S, by simp, part.trans own⟩
    · exact ⟨q, by simp [mem], part⟩
  have slotWrite : UserSpan p.writable (data + word bytes.length) 1 := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact span_part ses.write (part.trans own) (by norm_num [nextSlot])
    · have use := (work.usable q (List.mem_append_left _ mem)).1
      exact span_part (S := q) ⟨use.1, fun i lt => ⟨(use.2 i lt).1, (use.2 i lt).2.2⟩⟩ part
        (by norm_num [nextSlot])
  have srcHit : Hits (src, 1) src := by simp [Hits]
  have srcOwn := byte.own.hit (r := (src, 1)) srcHit
  have srcKept := trail2.keeps src srcOwn (outside_iff.mpr fun r mem hit =>
    byte.gap r mem src hit srcHit)
  obtain ⟨pc2, r2, f2, m2, fs2⟩ := t2
  obtain ⟨pc2, top2, kept2, tls2, df2⟩ := site
  dsimp only at *
  subst pc2 tls2
  rw [calleeSaved_all] at kept2
  simp only [List.forall_mem_cons] at regs1
  obtain ⟨r3, r5, r13, r14, r15, -⟩ := regs1
  obtain ⟨k3, k5, -, k13, k14, k15⟩ := kept2
  have small : sizeField cap bytes.length + 1 < 2 ^ 32 := by
    have := script.short
    unfold sizeField
    split <;> omega
  obtain ⟨-, t3, path3, pc3, tls3, regs3, v, value, mem3⟩ := insertStore (f := f2) (fs := fs2)
    (ses.code work2) (k5.trans (r5.trans live.obj)) (k14.trans (r14.trans live.src))
    (k13.trans (r13.trans place)) write read byte.read slotWrite script2.field small
  refine .code path3 ?_
  have gapObj : Apart (obj, 32) (src, 1) := byte.gap _ (by simp)
  have value : v.truncate 8 = b.toBitVec := by
    have keep : Changes [(obj, 32)] m2 (storeLE 4 m2 (obj + 28#64)
        (word (sizeField cap bytes.length + 1))) :=
      .store (off := 28) (List.mem_singleton.mpr rfl) (by norm_num) rfl _ _
    exact value.trans ((keep src (outside_iff.mpr fun r mem hit =>
      gapObj src (List.mem_singleton.mp mem ▸ hit) srcHit)).trans (srcKept.1.trans byte.value))
  have mem3 : t3.mem = snocMemory m2 obj data v cap bytes.length := mem3
  have c23 := snocMemory_changes m2 obj data v cap bytes.length
  rw [← mem3] at c23
  have objOwn : ∃ r ∈ S :: (scriptBlocks data cap ++ mine), Part (obj, 32) r :=
    ⟨S, by simp, own⟩
  have both {P : Word × Nat → Prop} (one : P (obj, 32)) (two : P (nextSlot data bytes.length)) :
      ∀ q ∈ [(obj, 32), nextSlot data bytes.length], P q := by simp [one, two]
  have work3 := work2.changes c23 (both objOwn slotOwn)
  have trail3 := trail2.changes c23 (both (work2.owned objOwn) (work2.owned slotOwn))
    (both ⟨_, by simp, .refl⟩ (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, by simp, part⟩
      · refine ⟨q, ?_, part⟩
        have := known q mem
        simp only [List.cons_append, List.mem_cons]
        exact .inr (.inr this)))
  have frame8 : Part (sp + 8#64, 56) (sp - BitVec.ofNat 64 4160, 4224) := by
    rw [BitVec.sub_eq_add_neg]
    exact .offsets (by decide)
  have saved3 : Slots t3.mem sp _ := saved2.changes c23 (lo := 8) (n := 56)
    (Clear.apart (r := (sp + 8#64, 56)) (both (gap.symm.mono_right frame8) (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (gap.symm.mono part).mono_right frame8
      · exact ((blocks q mem).mono part).mono_right (frame8.trans frame.inside))))
    (by simp [insertSaved])
  have script3 : HeapScript t3.mem obj data cap (bytes ++ [b]) := mem3 ▸ script2.snoc fits
    (fun some => (blocks (data, cap) (by simp [scriptBlocks_some some])).mono_right own) value
  obtain ⟨pc4, r4, f4, m4, fs4⟩ := t3
  dsimp only at *
  subst pc3 tls3
  simp only [List.forall_mem_cons] at regs3
  obtain ⟨-, t4, path4, pc4, top4, regs4, tls4, mem4⟩ := insertLeave (f := f4) (g := g)
    (ses.code work3) room (regs3.1.trans top2)
    (regs3.2.1.trans (k15.trans (r15.trans live.rest))) ses.tls (ses.canary work3) saved3 user
  refine .code path4 (next t4 ⟨pc4, top4, regs4, tls4, ?_⟩ (mem4 ▸ script3) (mem4 ▸ work3)
    (mem4 ▸ trail3))
  exact path4.direction.trans (path3.direction.trans df2)

/-- The object grows, and the insertion goes on. -/
private theorem insertGrown {t : State} {start heap : Memory}
    (ses : Session p H lib S base fs) (frame : StackFrame S 4160 64 sp)
    (work : HeapWork H S base start (scriptBlocks data cap ++ mine) (k + 1))
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript start obj data cap bytes) (long : 28 ≤ bytes.length)
    (limit : slack (bytes.length + 1) ≤ heapLimit)
    (byte : SourceByte p H start (insertRanges sp obj data cap) src b)
    (df : t.directionFlag = false)
    (state : InsertGrow p start g sp fs (readLE base (fs + 40#64) 8) back obj src
      bytes.length t heap)
    (user : back.toNat < 2 ^ 47)
    (next : ∀ v d c, CallSite (sp + 64#64) fs g back v →
      Extended H S base start v.mem mine (insertRanges sp obj data cap) k obj d c (bytes ++ [b]) →
      Served p lib post v) :
    Served p lib post t := by
  have back1 : (insert + 171).toNat < 2 ^ 47 := by decide
  have spots1 : Changes (spots sp [(8, 48), (18446744073709551608#64, 8)]) start t.mem :=
    state.call.changes (StackBlock.spots_cover state.keep (by decide)) (by decide)
  have work1 := frame.changes work spots1 (by decide)
  have part1 : ∀ q ∈ spots sp [(8, 48), (18446744073709551608#64, 8)],
      Part q (sp - BitVec.ofNat 64 4160, 4224) := insertFrame sp (by decide)
  have trail1 : HeapTrail H (insertRanges sp obj data cap) start t.mem [] :=
    HeapTrail.start.changes spots1 (frame.owned work (by decide)) fun q mem =>
      ⟨_, by simp [insertRanges], part1 q mem⟩
  have script1 : HeapScript t.mem obj data cap bytes := by
    refine script.after spots1 (fun q mem => (gap.mono (part1 q mem)).reads) fun q mem => ?_
    rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
    · exact (gap.mono (part1 q mem)).heads le_rfl (by omega)
    · exact ((work.away (data, cap) (by simp [scriptBlocks_some some])).mono_right
        ((part1 q mem).trans frame.inside)).symm.heads le_rfl block.fits
  have saved1 : Slots t.mem sp (insertSaved g (readLE base (fs + 40#64) 8) back) := by
    rw [state.call.mem, linkSlot_eq]
    exact state.saved.changes (rs := spots sp [(18446744073709551608#64, 8)]) (lo := 8) (n := 56)
      (.store (base := sp + 18446744073709551608#64) (size := 8) (off := 0)
        (by simp [spots]) (by decide) (by simp) _ _)
      (StackBlock.clearSpot sp 8 56 (by decide)) (by simp [insertSaved])
  have at_ : sp = sp - 48#64 + 48#64 := (BitVec.sub_add_cancel _ _).symm
  have inner : StackFrame S 4112 48 (sp - 48#64) :=
    frame.callee (taken := 48) at_ (by decide) (by decide) (by decide)
  have part2 : Part (sp - 48#64 - BitVec.ofNat 64 4112, 4160)
      (sp - BitVec.ofNat 64 4160, 4224) := by
    rw [BitVec.sub_sub]
    exact .head (by decide)
  have large : 28 < slack (bytes.length + 1) := by unfold slack; omega
  refine growScript ses inner (at_ ▸ state.call) df back1 work1 own (gap.mono part2) script1
    state.dst state.want large limit (by unfold slack; omega) fun v d site grown => ?_
  have trail2 := trail1.trans grown.trail fun q mem => by
    simp only [growRanges, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact ⟨_, by simp [insertRanges], part2⟩
    · exact ⟨_, by simp [insertRanges], .refl⟩
    · exact ⟨q, by simp [insertRanges, mem], .refl⟩
  have saved2 : Slots v.mem sp (insertSaved g (readLE base (fs + 40#64) 8) back) := by
    refine saved1.keeps grown.trail.keeps (lo := 8) (n := 56) ?_ ?_ (by simp [insertSaved])
    · exact work1.owned ⟨S, by simp, frame.slot 8 56 (by decide)⟩
    · have frame8 : Part (sp + 8#64, 56) S := frame.slot 8 56 (by decide)
      refine Clear.apart (r := (sp + 8#64, 56)) fun q mem => ?_
      simp only [growRanges, List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · have := Apart.behind (a := sp - 48#64 - BitVec.ofNat 64 4112) (n := 56) (k := 4160)
          4168#64 (by decide) (by decide)
        rw [show sp - 48#64 - BitVec.ofNat 64 4112 + 4168#64 = sp + 8#64 by
          rw [BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at this
        exact this.symm
      · refine gap.symm.mono_right ?_
        rw [BitVec.sub_eq_add_neg]
        exact .offsets (by decide)
      · exact (work1.away q (List.mem_append_left _ mem)).mono_right frame8
  have blocks : scriptBlocks d (slack (bytes.length + 1)) = [(d, slack (bytes.length + 1))] :=
    scriptBlocks_some large
  have block : ScriptBlock v.mem obj d (slack (bytes.length + 1)) bytes.length := by
    rcases grown.script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · omega
    · exact block
  obtain ⟨pc, r, f, m2, fs2⟩ := v
  obtain ⟨pc, top, kept, tls, df2⟩ := site
  dsimp only at *
  subst pc tls
  rw [calleeSaved_all] at kept
  obtain ⟨k3, k5, -, k13, k14, k15⟩ := kept
  have work2 : HeapWork H S base m2 (scriptBlocks d (slack (bytes.length + 1)) ++ mine) k := by
    rw [blocks]
    exact grown.work
  obtain ⟨-, w, path, pc, tls, mem, place, length, regs⟩ := insertRejoin (f := f) (fs := fs2)
    (ses.code work2) (k5.trans state.live.obj) (k13.trans state.place)
    (span_part ses.read own (by norm_num)) block
  simp only [List.forall_mem_cons] at regs
  obtain ⟨r4, r3, r5, r14, r15, -⟩ := regs
  rw [← mem] at work2 saved2 trail2
  have script2 := grown.script
  rw [← mem] at script2
  refine .code path (insertTail (data := d) (cap := slack (bytes.length + 1)) ses frame work2 trail2
    (by simp [blocks]) own gap script2 (.inr ⟨large, by unfold slack; omega⟩) byte pc
    (r4.trans (top.trans (BitVec.sub_add_cancel _ _))) tls (path.direction.trans df2)
    ⟨r3.trans (k3.trans state.live.index), r5.trans (k5.trans state.live.obj),
      r14.trans (k14.trans state.live.src), r15.trans (k15.trans state.live.rest)⟩ place length
    saved2 user fun v site script work trail => next v d _ site ⟨script, work, ?_⟩)
  simpa [insertRanges, blocks] using trail

/-- With room for the byte the insertion goes on directly. -/
private theorem insertRoom {t : State} {start : Memory}
    (ses : Session p H lib S base fs) (frame : StackFrame S 4160 64 sp)
    (work : HeapWork H S base start (scriptBlocks data cap ++ mine) k)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript start obj data cap bytes) (fits : ScriptFits cap (bytes.length + 1))
    (byte : SourceByte p H start (insertRanges sp obj data cap) src b)
    (df : t.directionFlag = false)
    (state : InsertReady p start g sp fs (readLE base (fs + 40#64) 8) back obj data src
      bytes.length t)
    (user : back.toNat < 2 ^ 47)
    (next : ∀ v d c, CallSite (sp + 64#64) fs g back v →
      Extended H S base start v.mem mine (insertRanges sp obj data cap) k obj d c (bytes ++ [b]) →
      Served p lib post v) :
    Served p lib post t := by
  have part1 : ∀ q ∈ spots sp [(8, 48)], Part q (sp - BitVec.ofNat 64 4160, 4224) :=
    insertFrame sp (by decide)
  have work1 := frame.changes work state.keep (by decide)
  have trail1 : HeapTrail H (insertRanges sp obj data cap) start t.mem [] :=
    HeapTrail.start.changes state.keep (frame.owned work (by decide)) fun q mem =>
      ⟨_, by simp [insertRanges], part1 q mem⟩
  have script1 : HeapScript t.mem obj data cap bytes := by
    refine script.after state.keep (fun q mem => (gap.mono (part1 q mem)).reads) fun q mem => ?_
    rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
    · exact (gap.mono (part1 q mem)).heads le_rfl (by omega)
    · exact ((work.away (data, cap) (by simp [scriptBlocks_some some])).mono_right
        ((part1 q mem).trans frame.inside)).symm.heads le_rfl block.fits
  refine insertTail ses frame work1 trail1 (by simp) own gap script1 fits byte state.pc state.top
    state.tls df state.live state.place state.length state.saved user
    fun v site script work trail => next v data cap site ⟨script, work, ?_⟩
  simpa [insertRanges] using trail.listed (more := scriptBlocks data cap) fun b mem => by simp [mem]

/-- One byte is appended to a script object. -/
theorem appendByte (ses : Session p H lib S base fs) (frame : StackFrame S 4160 64 sp)
    (call : Calling (sp + 64#64) fs g m insert back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (scriptBlocks data cap ++ mine) (k + 1))
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript u.mem obj data cap bytes)
    (limit : slack (bytes.length + 1) ≤ heapLimit)
    (dst : u.regs 7 = obj) (at_ : u.regs 6 = data + word bytes.length) (from_ : u.regs 2 = src)
    (byte : SourceByte p H u.mem (insertRanges sp obj data cap) src b)
    (next : ∀ v d c, CallSite (sp + 64#64) fs g back v →
      Extended H S base u.mem v.mem mine (insertRanges sp obj data cap) k obj d c (bytes ++ [b]) →
      Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses (by decide)
  have away := frame.guard ses
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have link := call.link
  have top := call.top
  have canary := ses.canary work
  obtain ⟨pc, r, f, m1, tls⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 64#64 - 8 = sp + 56#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  rcases script.form with ⟨short, rfl, rfl, field⟩ | ⟨some, block⟩
  · by_cases full : bytes.length = 28
    · rw [full] at field at_
      obtain ⟨-, t, path, heap, state⟩ := insertFull (f := f) (ses.code work) room top kept ses.tls
        away canary link dst at_ from_ (read.field 28 4 (by decide))
        (gap.reads.field 28 4 (by norm_num)) field
      exact .code path (insertGrown ses frame work own gap script full.ge limit byte
        (path.direction.trans df) (full ▸ state) user next)
    · obtain ⟨-, t, path, state⟩ := insertInline (f := f) (ses.code work) room top kept ses.tls
        away canary link dst at_ from_ (read.field 28 4 (by decide))
        (gap.reads.field 28 4 (by norm_num)) field (by omega)
      exact .code path (insertRoom ses frame work.fewer own gap script (.inl ⟨rfl, by omega⟩) byte
        (path.direction.trans df) state user next)
  · have small : bytes.length < 2 ^ 30 := by
      unfold slack heapLimit at limit
      omega
    obtain ⟨-, t, path, ⟨less, state⟩ | ⟨full, heap, state⟩⟩ := insertBlock (f := f)
      (ses.code work) room top kept ses.tls away canary link dst at_ from_ read gap.reads block
      small
    · exact .code path (insertRoom ses frame work.fewer own gap script (.inr ⟨some, less⟩) byte
        (path.direction.trans df) state user next)
    · exact .code path (insertGrown ses frame work own gap script (by omega) limit byte
        (path.direction.trans df) state user next)

/-- A script that stays inline needs no request. -/
theorem appendShort (ses : Session p H lib S base fs) (frame : StackFrame S 4160 64 sp)
    (call : Calling (sp + 64#64) fs g m insert back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (work : HeapWork H S base u.mem mine k)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript u.mem obj obj 0 bytes) (short : bytes.length < 28)
    (dst : u.regs 7 = obj) (at_ : u.regs 6 = obj + word bytes.length) (from_ : u.regs 2 = src)
    (byte : SourceByte p H u.mem (insertRanges sp obj obj 0) src b)
    (next : ∀ v, CallSite (sp + 64#64) fs g back v → HeapScript v.mem obj obj 0 (bytes ++ [b]) →
      HeapWork H S base v.mem mine k → HeapTrail H (insertRanges sp obj obj 0) u.mem v.mem [] →
      Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses (by decide)
  have away := frame.guard ses
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have link := call.link
  have top := call.top
  have canary := ses.canary work
  have field := script.field
  obtain ⟨pc, r, f, m1, tls⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 64#64 - 8 = sp + 56#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  obtain ⟨-, t, path, state⟩ := insertInline (f := f) (ses.code work) room top kept ses.tls
    away canary link dst at_ from_ (read.field 28 4 (by decide))
    (gap.reads.field 28 4 (by norm_num)) field short
  have part1 : ∀ q ∈ spots sp [(8, 48)], Part q (sp - BitVec.ofNat 64 4160, 4224) :=
    insertFrame sp (by decide)
  have work1 := frame.changes work state.keep (by decide)
  have trail1 : HeapTrail H (insertRanges sp obj obj 0) m1 t.mem [] :=
    HeapTrail.start.changes state.keep (frame.owned work (by decide)) fun q mem =>
      ⟨_, by simp [insertRanges], part1 q mem⟩
  have script1 : HeapScript t.mem obj obj 0 bytes :=
    script.after state.keep (fun q mem => (gap.mono (part1 q mem)).reads) fun q mem =>
      (gap.mono (part1 q mem)).heads le_rfl (by omega)
  exact .code path (insertTail (data := obj) (cap := 0) ses frame work1 trail1
    (by simp [scriptBlocks]) own gap script1 (.inl ⟨rfl, by omega⟩) byte state.pc state.top
    state.tls (path.direction.trans df) state.live state.place state.length state.saved user next)

end BtcLean.Impl.ISA.X86.CheckSig
