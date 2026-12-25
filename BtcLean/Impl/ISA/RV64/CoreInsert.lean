import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.RV64.CoreGrow
import BtcLean.Impl.ISA.RV64.CoreInsertEnter
import BtcLean.Impl.ISA.RV64.CoreInsertTail
import BtcLean.Impl.ISA.RV64.CoreSourceByte

/-!
  # Appending one byte to a script on RV64

  The signature push and the deletion both build scripts byte by byte.
  This is the whole prevector::insert call at the end of a script.

  Checked claims:
  * The object ends with the old bytes followed by the new one.
  * It grows at most once, by half of its size.
  * Nothing else in use changes, and the caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open X86 (Slots Counts.value)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell sp back data obj src : Word} {mine rs : List (Word × Nat)}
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

/-- The whole frame of the call, seen from the caller. -/
theorem insertFrame (sp : Word) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, ∃ z ∈ [((18446744073709547456#64 : Word), 4224)],
      (o.1 - z.1).toNat + o.2 ≤ z.2) :
    ∀ q ∈ spots sp os, Part q (sp - BitVec.ofNat 64 4160, 4224) := by
  intro q mem
  obtain ⟨r, own, part⟩ := spots_parts fit q mem
  obtain rfl : r = (sp + 18446744073709547456#64, 4224) := by simpa [spots] using own
  rwa [BitVec.sub_eq_add_neg]

/-- The stack of a storage call lies in the frame. -/
theorem insertCall (sp : Word) : Part (callRange sp) (sp - BitVec.ofNat 64 4160, 4224) := by
  rw [BitVec.sub_eq_add_neg]
  exact .offsets (by decide)

/-- The insertion from +58 on. -/
private theorem insertTail {t : State} {start : Memory} {news : List (Word × Nat)}
    {old : List (Word × Nat)}
    (ses : Session p H lib S base cell) (frame : StackFrame S 4160 64 sp)
    (work : HeapWork H S base t.mem (scriptBlocks data cap ++ mine) k)
    (trail : HeapTrail H ((sp - BitVec.ofNat 64 4160, 4224) :: (obj, 32) :: old) start t.mem news)
    (known : ∀ r ∈ scriptBlocks data cap, r ∈ old ++ news) (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript t.mem obj data cap bytes) (limit : bytes.length < 2 ^ 30)
    (fits : ScriptFits cap (bytes.length + 1))
    (byte : SourceByte p H start ((sp - BitVec.ofNat 64 4160, 4224) :: (obj, 32) :: old) src b)
    (pc : t.pc = insert + 58) (top : t.regs 2 = sp)
    (live : ∀ j ∈ saved, t.regs j =
      insertLive g obj src cell (data + word bytes.length) bytes.length j)
    (length : t.regs 15 = word bytes.length)
    (slots : Slots t.mem sp (insertSaved g (readLE base cell 8) back))
    (even : back.toNat % 2 = 0)
    (next : ∀ v, CallSite (sp + 64#64) g back v →
      HeapScript v.mem obj data cap (bytes ++ [b]) →
      HeapWork H S base v.mem (scriptBlocks data cap ++ mine) k →
      HeapTrail H ((sp - BitVec.ofNat 64 4160, 4224) :: (obj, 32) :: old) start v.mem news →
      Served p lib post v) :
    Served p lib post t := by
  obtain ⟨read, write⟩ := ses.stack own
  obtain ⟨pc0, r, m0⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨t1, path1, call, zero⟩ := insertShift (ses.code work) top live length
  obtain rfl : t1.mem = m0 := call.mem
  refine .code path1 (slide ses frame (by decide) call (by decide) work trail
    ⟨_, List.mem_cons_self, insertCall sp⟩ zero ?_)
  intro t2 site c02 _ work2 trail2
  have part02 : ∀ q ∈ [callRange sp], Part q (sp - BitVec.ofNat 64 4160, 4224) :=
    fun q mem => List.mem_singleton.mp mem ▸ insertCall sp
  have blocks (r) (mem : r ∈ scriptBlocks data cap) : Apart r S :=
    work.away r (List.mem_append_left _ mem)
  have count : (word bytes.length).toNat = bytes.length := Counts.value (by omega)
  have script2 : HeapScript t2.mem obj data cap bytes := by
    refine script.after c02 (fun q mem => (gap.mono (part02 q mem)).reads) fun q mem => ?_
    rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
    · exact (gap.mono (part02 q mem)).heads le_rfl (by omega)
    · exact ((blocks (data, cap) (by simp [scriptBlocks_some some])).mono_right
        ((part02 q mem).trans frame.inside)).symm.heads le_rfl block.fits
  have slots2 : Slots t2.mem sp _ := slots.changes c02 (lo := 8) (n := 56)
    (StackBlock.clearSpot (os := [(18446744073709547520#64, 4096)]) sp 8 56 (by decide))
    (by simp [insertSaved])
  obtain ⟨q, mem, part⟩ := script2.next_part fits
  have slotOwn : ∃ r ∈ S :: (scriptBlocks data cap ++ mine),
      Part (nextSlot data bytes.length) r := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨S, by simp, part.trans own⟩
    · exact ⟨q, by simp [mem], part⟩
  have slotWrite : Span p.writable (data + word bytes.length) 1 := ses.writable work2 slotOwn
  have srcHit : Hits (src, 1) src := by simp [Hits]
  have srcOwn := byte.own.hit (r := (src, 1)) srcHit
  have srcKept := trail2.keeps src srcOwn (outside_iff.mpr fun r mem hit =>
    byte.gap r mem src hit srcHit)
  obtain ⟨pc2, r2, m2⟩ := t2
  obtain ⟨pc2, top2, kept2⟩ := site
  dsimp only at *
  subst pc2
  have small : sizeField cap bytes.length + 1 < 2 ^ 31 := by
    unfold sizeField
    split <;> omega
  obtain ⟨t3, path3, pc3, regs3, v, value, mem3⟩ := insertStore (ses.code work2)
    (fun j mem => (kept2 j mem)) write read align byte.read slotWrite script2.field small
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
  have slots3 : Slots t3.mem sp _ := slots2.changes c23 (lo := 8) (n := 56)
    (Clear.apart (r := (sp + 8#64, 56)) (both (gap.symm.mono_right frame8) (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (gap.symm.mono part).mono_right frame8
      · exact ((blocks q mem).mono part).mono_right (frame8.trans frame.inside))))
    (by simp [insertSaved])
  have script3 : HeapScript t3.mem obj data cap (bytes ++ [b]) := mem3 ▸ script2.snoc fits
    (fun some => (blocks (data, cap) (by simp [scriptBlocks_some some])).mono_right own) value
  obtain ⟨pc4, r4, m4⟩ := t3
  dsimp only at *
  subst pc3
  simp only [List.forall_mem_cons] at regs3
  obtain ⟨t4, path4, pc4, top4, regs4, mem4⟩ := insertLeave (g := g) (ses.code work3)
    (frame.room ses) (regs3.1.trans top2) (fun j mem => (regs3.2 j mem).trans (kept2 j mem))
    (frame.seen ses work3) slots3 even
  exact .code path4 (next t4 ⟨pc4, top4, regs4⟩ (mem4 ▸ script3) (mem4 ▸ work3) (mem4 ▸ trail3))

/-- The record of the storage behind the prologue. -/
private theorem insertBegun {start heap : Memory} {os : List (Word × Nat)}
    (frame : StackFrame S 4160 64 sp)
    (work : HeapWork H S base start (scriptBlocks data cap ++ mine) k)
    (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript start obj data cap bytes) (keep : Changes (spots sp os) start heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 4160).toNat + o.2 ≤ 4160 + 64)
    (fit2 : ∀ o ∈ os, ∃ z ∈ [((18446744073709547456#64 : Word), 4224)],
      (o.1 - z.1).toNat + o.2 ≤ z.2) :
    HeapScript heap obj data cap bytes ∧
      HeapWork H S base heap (scriptBlocks data cap ++ mine) k ∧
      HeapTrail H (insertRanges sp obj data cap) start heap [] := by
  have part1 := insertFrame sp fit2
  refine ⟨script.after keep (fun q mem => (gap.mono (part1 q mem)).reads) fun q mem => ?_,
    frame.changes work keep fit, HeapTrail.start.changes keep (frame.owned work fit) fun q mem =>
      ⟨_, by simp [insertRanges], part1 q mem⟩⟩
  rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
  · exact (gap.mono (part1 q mem)).heads le_rfl (by omega)
  · exact ((work.away (data, cap) (by simp [scriptBlocks_some some])).mono_right
      ((part1 q mem).trans frame.inside)).symm.heads le_rfl block.fits

/-- The object grows, and the insertion goes on. -/
private theorem insertGrown {t : State} {start heap : Memory}
    (ses : Session p H lib S base cell) (frame : StackFrame S 4160 64 sp)
    (work : HeapWork H S base start (scriptBlocks data cap ++ mine) (k + 1))
    (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript start obj data cap bytes) (long : 28 ≤ bytes.length)
    (limit : slack (bytes.length + 1) ≤ heapLimit)
    (byte : SourceByte p H start (insertRanges sp obj data cap) src b)
    (state : InsertGrow start g sp cell (readLE base cell 8) back obj src bytes.length t heap)
    (even : back.toNat % 2 = 0)
    (next : ∀ v d c, CallSite (sp + 64#64) g back v →
      Extended H S base start v.mem mine (insertRanges sp obj data cap) k obj d c (bytes ++ [b]) →
      Served p lib post v) :
    Served p lib post t := by
  obtain ⟨⟨place, call⟩, dst, want, keep, slots1⟩ := state
  obtain rfl : t.mem = heap := call.mem
  have count : bytes.length < 2 ^ 30 := by unfold slack heapLimit at limit; omega
  obtain ⟨script1, work1, trail1⟩ := insertBegun frame work gap script keep (by decide) (by decide)
  have at_ : sp = sp - 64#64 + 64#64 := (BitVec.sub_add_cancel _ _).symm
  have inner : StackFrame S 4096 64 (sp - 64#64) :=
    frame.callee (taken := 64) at_ (by decide) (by decide) (by decide)
  have part2 : Part (sp - 64#64 - BitVec.ofNat 64 4096, 4160)
      (sp - BitVec.ofNat 64 4160, 4224) := by
    rw [BitVec.sub_sub]
    exact .head (by decide)
  have large : 28 < slack (bytes.length + 1) := by unfold slack; omega
  refine growScript ses inner (at_ ▸ call) (by decide) work1 align own (gap.mono part2) script1
    dst want large limit (by unfold slack; omega) fun v d site grown => ?_
  have trail2 := trail1.trans grown.trail fun q mem => by
    simp only [growRanges, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · exact ⟨_, by simp [insertRanges], part2⟩
    · exact ⟨_, by simp [insertRanges], .refl⟩
    · exact ⟨q, by simp [insertRanges, mem], .refl⟩
  have slots2 : Slots v.mem sp (insertSaved g (readLE base cell 8) back) := by
    refine slots1.keeps grown.trail.keeps (lo := 8) (n := 56) ?_ ?_ (by simp [insertSaved])
    · exact work1.owned ⟨S, by simp, frame.slot 8 56 (by decide)⟩
    · have frame8 : Part (sp + 8#64, 56) S := frame.slot 8 56 (by decide)
      refine Clear.apart (r := (sp + 8#64, 56)) fun q mem => ?_
      simp only [growRanges, List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
        exact apart_offsets (by decide)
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
  have work2 : HeapWork H S base v.mem (scriptBlocks d (slack (bytes.length + 1)) ++ mine) k := by
    rw [blocks]
    exact grown.work
  have script2 := grown.script
  obtain ⟨pc, r, m2⟩ := v
  obtain ⟨pc, top, kept⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨w, path, pc, mem, length, top2, live⟩ := insertRejoin (ses.code work2) kept
    (ses.stack own).1 align block count
  rw [← mem] at work2 slots2 trail2 script2
  refine .code path (insertTail (data := d) (cap := slack (bytes.length + 1)) ses frame work2 trail2
    (by simp [blocks]) align own gap script2 count (.inr ⟨large, by unfold slack; omega⟩) byte pc
    (top2.trans (top.trans (BitVec.sub_add_cancel _ _))) live length slots2 even
    fun v site script work trail => next v d _ site ⟨script, work, ?_⟩)
  simpa [insertRanges, blocks] using trail

/-- With room for the byte the insertion goes on directly. -/
private theorem insertRoom {t : State} {start : Memory}
    (ses : Session p H lib S base cell) (frame : StackFrame S 4160 64 sp)
    (work : HeapWork H S base start (scriptBlocks data cap ++ mine) k)
    (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript start obj data cap bytes) (count : bytes.length < 2 ^ 30)
    (fits : ScriptFits cap (bytes.length + 1))
    (byte : SourceByte p H start (insertRanges sp obj data cap) src b)
    (state : InsertReady start g sp cell (readLE base cell 8) back obj data src bytes.length t)
    (even : back.toNat % 2 = 0)
    (next : ∀ v, CallSite (sp + 64#64) g back v →
      HeapScript v.mem obj data cap (bytes ++ [b]) →
      HeapWork H S base v.mem (scriptBlocks data cap ++ mine) k →
      HeapTrail H (insertRanges sp obj data cap) start v.mem [] → Served p lib post v) :
    Served p lib post t := by
  obtain ⟨script1, work1, trail1⟩ :=
    insertBegun frame work gap script state.keep (by decide) (by decide)
  exact insertTail ses frame work1 trail1 (by simp) align own gap script1 count fits byte state.pc
    state.top state.live state.length state.saved even next

/-- One byte is appended to a script object. -/
theorem appendByte (ses : Session p H lib S base cell) (frame : StackFrame S 4160 64 sp)
    (call : Calling (sp + 64#64) g m insert back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem (scriptBlocks data cap ++ mine) (k + 1))
    (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript u.mem obj data cap bytes)
    (limit : slack (bytes.length + 1) ≤ heapLimit)
    (dst : u.regs 10 = obj) (at_ : u.regs 11 = data + word bytes.length) (from_ : u.regs 12 = src)
    (byte : SourceByte p H u.mem (insertRanges sp obj data cap) src b)
    (next : ∀ v d c, CallSite (sp + 64#64) g back v →
      Extended H S base u.mem v.mem mine (insertRanges sp obj data cap) k obj d c (bytes ++ [b]) →
      Served p lib post v) :
    Served p lib post u := by
  have read := (ses.stack own).1
  have small : bytes.length < 2 ^ 30 := by
    unfold slack heapLimit at limit
    omega
  have stay (t : State) (room : InsertReady u.mem g sp cell (readLE base cell 8) back obj data src
      bytes.length t) (fits : ScriptFits cap (bytes.length + 1)) : Served p lib post t :=
    insertRoom ses frame work.fewer align own gap script small fits byte room even
      fun v site script work trail => next v data cap site ⟨script, work, by
        simpa using trail.listed (more := scriptBlocks data cap)
          fun b mem => by simp [insertRanges, mem]⟩
  have code := ses.code work
  have seen := frame.seen ses work
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rcases script.form with ⟨short, rfl, rfl, field⟩ | ⟨some, block⟩
  · have access := field_access read align 28#64 4 (by decide) (by decide)
    by_cases full : bytes.length = 28
    · rw [full] at field at_
      obtain ⟨t, path, heap, state⟩ := insertFull code (frame.room ses) top kept link seen dst at_
        from_ access (gap.reads.field 28 4 (by norm_num)) field
      exact .code path (insertGrown ses frame work align own gap script full.ge limit byte
        (full ▸ state) even next)
    · obtain ⟨t, path, state⟩ := insertInline code (frame.room ses) top kept link seen dst at_
        from_ access (gap.reads.field 28 4 (by norm_num)) field (by omega)
      exact .code path (stay t state (.inl ⟨rfl, by omega⟩))
  · obtain ⟨t, path, ⟨less, state⟩ | ⟨full, heap, state⟩⟩ := insertBlock code (frame.room ses) top
      kept link seen dst at_ from_ read align gap.reads block small
    · exact .code path (stay t state (.inr ⟨some, less⟩))
    · exact .code path (insertGrown ses frame work align own gap script (by omega) limit byte
        state even next)

/-- A script that stays inline needs no request. -/
theorem appendShort (ses : Session p H lib S base cell) (frame : StackFrame S 4160 64 sp)
    (call : Calling (sp + 64#64) g m insert back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine k) (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4160, 4224) (obj, 32))
    (script : HeapScript u.mem obj obj 0 bytes) (short : bytes.length < 28)
    (dst : u.regs 10 = obj) (at_ : u.regs 11 = obj + word bytes.length) (from_ : u.regs 12 = src)
    (byte : SourceByte p H u.mem (insertRanges sp obj obj 0) src b)
    (next : ∀ v, CallSite (sp + 64#64) g back v → HeapScript v.mem obj obj 0 (bytes ++ [b]) →
      HeapWork H S base v.mem mine k → HeapTrail H (insertRanges sp obj obj 0) u.mem v.mem [] →
      Served p lib post v) :
    Served p lib post u := by
  have field := script.field
  have read : Span p.readable obj 32 := (ses.stack own).1
  have code := ses.code work
  have seen := frame.seen ses work
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  obtain ⟨t, path, state⟩ := insertInline code (frame.room ses) top kept link seen dst at_ from_
    (field_access read align 28#64 4 (by decide) (by decide))
    (gap.reads.field 28 4 (by norm_num)) field short
  exact .code path (insertRoom (data := obj) (cap := 0) ses frame work align own gap script
    (by omega) (.inl ⟨rfl, by omega⟩) byte state even next)

end BtcLean.Impl.ISA.RV64.CoreSpend
