import BtcLean.Impl.ISA.HeapScriptAppend
import BtcLean.Impl.ISA.RV64.CoreBytesInput
import BtcLean.Impl.ISA.RV64.CoreInsert
import BtcLean.Impl.ISA.RV64.CorePushCopy
import BtcLean.Impl.ISA.RV64.CorePushLength
import BtcLean.Script.Interpreter.FindAndDelete

/-!
  # Serializing the signature as a push on RV64

  This is the whole call of CScript << vector on an empty script. Legacy
  signature hashing deletes the resulting push from the script code.

  Checked claims:
  * The object ends with exactly the reference push of the signature.
  * Nothing else in use changes, and the caller's registers are restored.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.low Counts.value StackReads.skip StackReads.four)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m start : Memory} {cell sp back data obj vec ptr : Word}
  {mine news : List (Word × Nat)} {k cap : Nat} {g L : Nat → Word} {u t : State}
  {post : State → Prop} {bytes sig : List UInt8} {b : UInt8}

/-- The ranges that the call may change: its stack and the object. -/
def pushRanges (sp obj : Word) : List (Word × Nat) :=
  [(sp - BitVec.ofNat 64 4224, 4352), (obj, 32)]

/-- The whole frame of the call, seen from the caller. -/
theorem pushFrame (sp : Word) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, ∃ z ∈ [((18446744073709547392#64 : Word), 4352)],
      (o.1 - z.1).toNat + o.2 ≤ z.2) :
    ∀ q ∈ spots sp os, Part q (sp - BitVec.ofNat 64 4224, 4352) := by
  intro q mem
  obtain ⟨r, own, part⟩ := spots_parts fit q mem
  obtain rfl : r = (sp + 18446744073709547392#64, 4352) := by simpa [spots] using own
  rwa [BitVec.sub_eq_add_neg]

/-- The stack of a storage call lies in the frame. -/
theorem pushCall (sp : Word) : Part (callRange sp) (sp - BitVec.ofNat 64 4224, 4352) := by
  rw [BitVec.sub_eq_add_neg]
  exact .offsets (by decide)

/-- What the body keeps between its calls. The callee-saved registers have
the values `L`. -/
private structure Body (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine news : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp cell back obj pc : Word)
    (L : Nat → Word) (t : State) : Prop where
  site : CallSite sp L pc t
  work : HeapWork H S base t.mem mine k
  trail : HeapTrail H (pushRanges sp obj) start t.mem news
  slots : Slots t.mem sp (pushSaved g (readLE base cell 8) back)

/-- The object is not in the frame. -/
private theorem object_apart (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32)) :
    Apart (obj, 32) (sp + 40#64, 88) := by
  refine gap.symm.mono_right ?_
  rw [BitVec.sub_eq_add_neg]
  exact .offsets (by decide)

/-- One waiting byte is appended by a call from the body. -/
private theorem pushByte {heap : Memory} {off site : Word}
    (ses : Session p H lib S base cell) (frame : StackFrame S 4224 128 sp)
    (work : HeapWork H S base m mine k) (trail : HeapTrail H (pushRanges sp obj) start m news)
    (align : obj.toNat % 8 = 0) (own : Part (obj, 32) S)
    (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32))
    (script : HeapScript m obj obj 0 bytes) (short : bytes.length < 28)
    (call : Calling sp L heap insert site t) (even : site.toNat % 2 = 0)
    (keep : Changes (spots sp [(27, 4), (40, 8), (56, 72)]) m heap)
    (slots : Slots heap sp (pushSaved g (readLE base cell 8) back)) (dst : t.regs 10 = obj)
    (place : t.regs 11 = obj + word bytes.length) (src : t.regs 12 = sp + off)
    (low : off ∈ [(27 : Word), 28, 29, 30]) (byte : heap (sp + off) = b.toBitVec)
    (next : ∀ v, Body H S base start mine news k g sp cell back obj site L v →
      HeapScript v.mem obj obj 0 (bytes ++ [b]) → Served p lib post v) :
    Served p lib post t := by
  have at_ : sp = sp - 64#64 + 64#64 := (BitVec.sub_add_cancel _ _).symm
  have inner : StackFrame S 4160 64 (sp - 64#64) :=
    frame.callee (taken := 64) at_ (by decide) (by decide) (by decide)
  have part : Part (sp - 64#64 - BitVec.ofNat 64 4160, 4224)
      (sp - BitVec.ofNat 64 4224, 4352) := by
    rw [BitVec.sub_sub]
    exact .head (by decide)
  obtain rfl : t.mem = heap := call.mem
  have part1 := pushFrame sp (os := [(27, 4), (40, 8), (56, 72)]) (by decide)
  have work1 := frame.changes work keep (by decide)
  have trail1 := trail.changes keep (frame.owned work (by decide)) fun q mem =>
    ⟨_, by simp [pushRanges], part1 q mem⟩
  have script1 : HeapScript t.mem obj obj 0 bytes :=
    script.after keep (fun q mem => (gap.mono (part1 q mem)).reads) fun q mem =>
      (gap.mono (part1 q mem)).heads le_rfl (by omega)
  -- the slots above the callee's frame
  have above (o : Word) (n : Nat) (fit : 4224 ≤ (o - 18446744073709547392#64).toNat ∧
      (o - 18446744073709547392#64).toNat + n ≤ 2 ^ 64) :
      Apart (sp - 64#64 - BitVec.ofNat 64 4160, 4224) (sp + o, n) := by
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact apart_offsets fit
  have source : SourceByte p H t.mem (insertRanges (sp - 64#64) obj obj 0) (sp + off) b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at low
    have slot : Part (sp + off, 1) (sp - BitVec.ofNat 64 4224, 4352) := by
      rw [BitVec.sub_eq_add_neg]
      rcases low with rfl | rfl | rfl | rfl <;> exact .offsets (by decide)
    refine ⟨(ses.stack (slot.trans frame.inside)).1,
      work1.owned ⟨S, by simp, slot.trans frame.inside⟩, ?_, byte⟩
    simp only [insertRanges, scriptBlocks_none, List.forall_mem_cons]
    refine ⟨?_, (gap.mono slot).symm, by simp⟩
    rcases low with rfl | rfl | rfl | rfl <;> exact above _ _ (by decide)
  refine appendShort ses inner (at_ ▸ call) even work1 align own (gap.mono part) script1 short dst
    place src source fun v site script work trail => ?_
  refine next v ⟨⟨site.pc, site.top.trans at_.symm, site.kept⟩, work, ?_, ?_⟩ script
  · refine trail1.trans trail fun q mem => ?_
    simp only [insertRanges, scriptBlocks_none, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, by simp [pushRanges], part⟩
    · exact ⟨_, by simp [pushRanges], .refl⟩
  · refine slots.keeps trail.keeps (lo := 40) (n := 88)
      (work1.owned ⟨S, by simp, frame.slot 40 88 (by decide)⟩) ?_ (by simp [pushSaved])
    refine Clear.apart (r := (sp + 40#64, 88)) ?_
    simp only [insertRanges, scriptBlocks_none, List.forall_mem_cons]
    exact ⟨above _ _ (by decide), object_apart gap, by simp⟩

/-- A shift of zero bytes keeps the body's facts. -/
private theorem pushSlide {pc site : Word} {M : Nat → Word} {w : State}
    (ses : Session p H lib S base cell)
    (frame : StackFrame S 4224 128 sp)
    (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32))
    (body : Body H S base start mine news k g sp cell back obj pc L t)
    (script : HeapScript t.mem obj data cap bytes) (known : ∀ r ∈ scriptBlocks data cap, r ∈ mine)
    (call : Calling sp M t.mem (HeapService.move).base site w)
    (even : site.toNat % 2 = 0) (zero : w.regs 12 = 0)
    (next : ∀ v, Body H S base start mine news k g sp cell back obj site M v →
      HeapScript v.mem obj data cap bytes → Served p lib post v) :
    Served p lib post w := by
  have mem : w.mem = t.mem := call.mem
  refine slide ses frame (by decide) call even (mem ▸ body.work) (mem ▸ body.trail)
    ⟨_, List.mem_cons_self, pushCall sp⟩ zero fun v site keep _ work trail => ?_
  rw [mem] at keep
  refine next v ⟨site, work, trail, ?_⟩ ?_
  · exact body.slots.changes keep (lo := 40) (n := 88)
      (StackBlock.clearSpot (os := [(18446744073709547520#64, 4096)]) sp 40 88 (by decide))
      (by simp [pushSaved])
  · have part : ∀ q ∈ [callRange sp], Part q (sp - BitVec.ofNat 64 4224, 4352) :=
      fun q mem => List.mem_singleton.mp mem ▸ pushCall sp
    refine script.after keep (fun q mem => (gap.mono (part q mem)).reads) fun q mem => ?_
    rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
    · exact (gap.mono (part q mem)).heads le_rfl (by omega)
    · exact ((body.work.away (data, cap) (known _ (by simp [scriptBlocks_some some]))).mono_right
        ((part q mem).trans frame.inside)).symm.heads le_rfl block.fits

/-- The copy of the signature and the return. -/
private theorem pushFinish
    (ses : Session p H lib S base cell) (frame : StackFrame S 4224 128 sp)
    (align : obj.toNat % 8 = 0) (own : Part (obj, 32) S)
    (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32)) {old : Nat}
    (body : Body H S base start (scriptBlocks data cap ++ mine) news k g sp cell back obj
      (push + 138) (pushCopy g obj cell (data + word bytes.length) ptr sig.length old) t)
    (known : ∀ r ∈ scriptBlocks data cap, r ∈ news)
    (script : HeapScript t.mem obj data cap bytes) (few : bytes.length ≤ 3)
    (fits : ScriptFits cap (bytes.length + sig.length))
    (operand : BytesInput p H start (pushRanges sp obj) vec ptr sig) (even : back.toNat % 2 = 0)
    (next : ∀ v, CallSite (sp + 128#64) g back v → v.regs 10 = obj →
      HeapScript v.mem obj data cap (bytes ++ sig) →
      HeapWork H S base v.mem (scriptBlocks data cap ++ mine) k →
      HeapTrail H (pushRanges sp obj) start v.mem news → Served p lib post v) :
    Served p lib post t := by
  obtain ⟨read, write⟩ := ses.stack own
  obtain ⟨⟨pc, top, live⟩, work, trail, slots⟩ := body
  obtain ⟨pc, r, m0⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨loc, place⟩ : ∃ loc, loc = data + word bytes.length := ⟨_, rfl⟩
  rw [← place] at live
  have small := operand.small
  have total : sizeField cap (bytes.length + sig.length) =
      sizeField cap bytes.length + sig.length := by
    unfold sizeField
    split <;> omega
  have bound : sizeField cap bytes.length + sig.length < 2 ^ 31 := by
    unfold sizeField
    split <;> omega
  obtain ⟨q, mem, part⟩ := script.tail_part fits
  rw [← place] at part
  have inside : ∃ r ∈ S :: (scriptBlocks data cap ++ mine), Part (loc, sig.length) r := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨S, by simp, part.trans own⟩
    · exact ⟨q, by simp [mem], part⟩
  have writeLoc : Span p.writable loc sig.length :=
    ses.writable work (r := (loc, sig.length)) inside
  have listed : ∃ r ∈ pushRanges sp obj ++ news, Part (loc, sig.length) r := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp [pushRanges], part⟩
    · exact ⟨q, by simp [known q mem], part⟩
  have away : Apart (loc, sig.length) (ptr, sig.length) :=
    (operand.later trail (List.forall_mem_singleton.mpr listed)).clearData _
      (List.mem_singleton_self _)
  obtain ⟨t1, path1, pc1, mem1, regs1, last1, source1⟩ := pushCount (ses.code work) live read
    write align script.field bound
  rw [← total] at mem1
  have c1 : Changes [(obj + 28#64, 4), (loc, sig.length)] m0 t1.mem := by
    rw [mem1]
    exact .store (base := obj + 28#64) (size := 4) (off := 0) (by simp) (by decide) (by simp) _ _
  have obj28 : Part (obj + 28#64, 4) (obj, 32) := .at_ (s := (obj, 32)) _ 4 (by norm_num)
  have both {P : Word × Nat → Prop} (one : P (obj + 28#64, 4)) (two : P (loc, sig.length)) :
      ∀ q ∈ [(obj + 28#64, 4), (loc, sig.length)], P q := by simp [one, two]
  have insideAll := both (P := fun q => ∃ r ∈ S :: (scriptBlocks data cap ++ mine), Part q r)
    ⟨S, by simp, obj28.trans own⟩ inside
  have work1 := work.changes c1 insideAll
  have listedAll := both (P := fun q => ∃ r ∈ pushRanges sp obj ++ news, Part q r)
    ⟨_, by simp [pushRanges], obj28⟩ listed
  have trail1 := trail.changes c1 (fun q mem => work.owned (insideAll q mem)) listedAll
  obtain ⟨t2, path2, pc2, copied, regs2⟩ : ∃ t2, CheckedTrace p t1 t2 ∧
      t2.pc = push + 176 ∧ ByteCopy t1.mem t2.mem loc ptr sig.length sig.length ∧
      ∀ j ∈ [2, 9, 18, 19, 20, 21, 22, 23, 3, 4, 24, 25, 26, 27], t2.regs j = t1.regs j := by
    by_cases none : sig.length = 0
    · refine ⟨t1, .refl, pc1.trans (ite_eq_left none), ?_, fun _ _ => rfl⟩
      rw [none]
      exact .start
    · obtain ⟨pc1', r1, m1⟩ := t1
      obtain rfl : pc1' = push + 160 := pc1.trans (ite_eq_right none)
      exact pushLoop (ses.code work1) source1
        ((regs1 8 (by simp [saved])).trans (live 8 (by simp [saved]))) last1 (by omega) (by omega)
        operand.readData writeLoc away.reads
  have c2 : Changes [(obj + 28#64, 4), (loc, sig.length)] m0 t2.mem :=
    c1.trans (copied.changes.mono (by simp))
  have work2 := work.changes c2 insideAll
  have trail2 := trail.changes c2 (fun q mem => work.owned (insideAll q mem)) listedAll
  have apart (some : 28 < cap) : Apart (data, cap) S :=
    work.away _ (by simp [scriptBlocks_some some])
  have gapObj := object_apart gap
  have slots2 : Slots t2.mem sp _ := slots.changes c2 (lo := 40) (n := 88)
    (Clear.apart (r := (sp + 40#64, 88)) (both (gapObj.mono obj28) (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact gapObj.mono part
      · exact ((work.away q (List.mem_append_left _ mem)).mono part).mono_right
          (frame.slot 40 88 (by decide)))))
    (by simp [pushSaved])
  have script2 : HeapScript t2.mem obj data cap (bytes ++ sig) := by
    refine script.append fits (fun some => (apart some).mono_right own) (place ▸ c2) ?_ ?_
    · have far := script.tail_field fits fun some => (apart some).mono_right own
      rw [← place] at far
      rw [copied.changes.read (.single far.reads), mem1, StackReads.four,
        Counts.low (n := sizeField cap (bytes.length + sig.length)) (by omega)]
    · rw [← place, copied.argument (by omega)]
      exact (operand.now trail1).data
  obtain ⟨pc3, r3, m3⟩ := t2
  dsimp only at *
  subst pc2
  obtain ⟨t4, path4, pc4, top4, regs4, mem4, result⟩ := pushLeave (g := g) (ses.code work2)
    (frame.room ses) ((regs2 2 (by simp)).trans ((regs1 2 (by simp)).trans top))
    (fun j mem => (regs2 j (by simp at mem ⊢; omega)).trans
      ((regs1 j (by simp [saved] at mem ⊢; omega)).trans
        (live j (by simp [saved] at mem ⊢; omega))))
    (frame.seen ses work2) slots2 even
  exact .code (path1.trans (path2.trans path4)) (next t4 ⟨pc4, top4, regs4⟩ result
    (mem4 ▸ script2) (mem4 ▸ work2) (mem4 ▸ trail2))

/-- Everything after the length bytes. -/
private theorem pushRest (ses : Session p H lib S base cell) (frame : StackFrame S 4224 128 sp)
    (align : obj.toNat % 8 = 0) (own : Part (obj, 32) S)
    (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32)) {x y z : Word} {site : Word}
    (either : site = 82 ∨ site = 288)
    (body : Body H S base start mine [] (k + 1) g sp cell back obj (push + site)
      (pushLive (pushBusy g x y z) vec obj cell) t)
    (script : HeapScript t.mem obj obj 0 bytes)
    (short : bytes.length ≤ 3) (operand : BytesInput p H start (pushRanges sp obj) vec ptr sig)
    (limit : slack (bytes.length + sig.length) ≤ heapLimit) (even : back.toNat % 2 = 0)
    (next : ∀ v d c, CallSite (sp + 128#64) g back v → v.regs 10 = obj →
      Extended H S base start v.mem mine (pushRanges sp obj) k obj d c (bytes ++ sig) →
      Served p lib post v) :
    Served p lib post t := by
  have read : Span p.readable obj 32 := (ses.stack own).1
  have small := operand.small
  have field : readLE t.mem (obj + 28#64) 4 = word bytes.length := script.field
  have body0 := body
  obtain ⟨⟨pc, top, live⟩, work, trail, slots⟩ := body
  obtain ⟨pc, r, m0⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨w, path, ⟨fits, call, zero⟩ | ⟨big, call, dst, want⟩⟩ :=
    pushReserve (ses.code work) site either top live
      (field_access read align 28#64 4 (by decide) (by decide)) field operand.read operand.even
      (operand.now trail).first (operand.now trail).last short small
  · rw [pushCopy_busy] at call
    refine .code path (pushSlide ses frame gap body0 script (by simp [scriptBlocks_none]) call
      (by decide) zero fun v body script => ?_)
    exact pushFinish (data := obj) (cap := 0) ses frame align own gap
      { body with work := body.work.fewer } (by simp [scriptBlocks_none]) script short
      (.inl ⟨rfl, fits⟩) operand even
      fun v site result script work trail => next v obj 0 site result ⟨script, work, trail⟩
  · rw [pushCopy_busy] at call
    have mem : w.mem = m0 := call.mem
    have at_ : sp = sp - 64#64 + 64#64 := (BitVec.sub_add_cancel _ _).symm
    have inner : StackFrame S 4096 64 (sp - 64#64) :=
      frame.callee (taken := 64) at_ (by decide) (by decide) (by decide)
    have part : Part (sp - 64#64 - BitVec.ofNat 64 4096, 4160)
        (sp - BitVec.ofNat 64 4224, 4352) := by
      rw [BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      exact .offsets (by decide)
    have above : Apart (sp - 64#64 - BitVec.ofNat 64 4096, 4160) (sp + 40#64, 88) := by
      rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
      exact apart_offsets (by decide)
    have large : 28 < slack (bytes.length + sig.length) := by unfold slack; omega
    refine .code path (growScript (data := obj) (cap := 0) ses inner (at_ ▸ call)
      (by decide) (mem ▸ work) align own (gap.mono part) (mem ▸ script) dst want large limit
      (by unfold slack; omega) fun v d site grown => ?_)
    rw [mem] at grown
    have slots2 : Slots v.mem sp (pushSaved g (readLE base cell 8) back) := by
      refine slots.keeps grown.trail.keeps (lo := 40) (n := 88)
        (work.owned ⟨S, by simp, frame.slot 40 88 (by decide)⟩) ?_ (by simp [pushSaved])
      refine Clear.apart (r := (sp + 40#64, 88)) ?_
      simp only [growRanges, scriptBlocks_none, List.forall_mem_cons]
      exact ⟨above, object_apart gap, by simp⟩
    have trail2 := trail.trans grown.trail fun q mem => by
      simp only [growRanges, scriptBlocks_none, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, by simp [pushRanges], part⟩
      · exact ⟨_, by simp [pushRanges], .refl⟩
    have body2 : Body H S base start ((d, slack (bytes.length + sig.length)) :: mine)
        [(d, slack (bytes.length + sig.length))] k g sp cell back obj (push + 490)
        (pushCopy g obj cell (word bytes.length) ptr sig.length bytes.length) v :=
      ⟨⟨site.pc, site.top.trans at_.symm, site.kept⟩, grown.work, trail2, slots2⟩
    have blocks := scriptBlocks_some (data := d) large
    have block : ScriptBlock v.mem obj d (slack (bytes.length + sig.length)) bytes.length := by
      rcases grown.script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
      · omega
      · exact block
    have body3 := body2
    obtain ⟨⟨pc, top, live⟩, work2, -, -⟩ := body2
    have script2 := grown.script
    obtain ⟨pc, r2, m2⟩ := v
    dsimp only at *
    subst pc
    obtain ⟨x, path2, call, zero⟩ := pushGrown (ses.code work2) top live read align block short
    refine .code path2 (pushSlide ses frame gap body3 script2 (by simp [blocks]) call
      (by decide) zero fun v body script => ?_)
    refine pushFinish (data := d) (cap := slack (bytes.length + sig.length)) (mine := mine) ses
      frame align own gap { body with work := by rw [blocks]; exact body.work } (by simp [blocks])
      script short (.inr ⟨large, by unfold slack; omega⟩) operand even
      fun v site result script work trail => next v d _ site result ⟨script, work, ?_⟩
    rwa [blocks]

/-- One length byte follows the opcode 0x4c. -/
private theorem pushOne (ses : Session p H lib S base cell) (frame : StackFrame S 4224 128 sp)
    (align : obj.toNat % 8 = 0) (own : Part (obj, 32) S)
    (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32))
    (body : Body H S base start mine [] k g sp cell back obj (push + 250)
      (pushLive g vec obj cell) t)
    (script : HeapScript t.mem obj obj 0 [b])
    (operand : BytesInput p H start (pushRanges sp obj) vec ptr sig)
    (next : ∀ v, Body H S base start mine [] k g sp cell back obj (push + 288)
      (pushLive g vec obj cell) v →
      HeapScript v.mem obj obj 0 [b, UInt8.ofNat sig.length] → Served p lib post v) :
    Served p lib post t := by
  have read : Span p.readable obj 32 := (ses.stack own).1
  have field : readLE t.mem (obj + 28#64) 4 = word 1 := script.field
  obtain ⟨⟨pc, top, live⟩, work, trail, slots⟩ := body
  obtain ⟨pc, r, m0⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨w, path, heap, call, dst, place, src, byte, keep⟩ := pushLength (ses.code work)
    (frame.room ses) top live (field_access read align 28#64 4 (by decide) (by decide)) field
    operand.read operand.even (operand.now trail).first (operand.now trail).last
  exact .code path (pushByte (b := UInt8.ofNat sig.length) (bytes := [b]) ses frame work trail
    align own gap script (by simp) call (by decide) (StackBlock.spots_cover keep (by decide))
    (slots.changes keep (lo := 40) (n := 88) (StackBlock.clearSpot sp 40 88 (by decide))
      (by simp [pushSaved])) dst place src (by decide) byte next)

/-- Two length bytes follow the opcode 0x4d. -/
private theorem pushTwo (ses : Session p H lib S base cell) (frame : StackFrame S 4224 128 sp)
    (align : obj.toNat % 8 = 0) (own : Part (obj, 32) S)
    (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32))
    (body : Body H S base start mine [] k g sp cell back obj (push + 380)
      (pushLive g vec obj cell) t)
    (script : HeapScript t.mem obj obj 0 [b])
    (operand : BytesInput p H start (pushRanges sp obj) vec ptr sig) (small : sig.length < 2 ^ 16)
    (next : ∀ v x y z, Body H S base start mine [] k g sp cell back obj (push + 82)
      (pushLive (pushBusy g x y z) vec obj cell) v →
      HeapScript v.mem obj obj 0
        [b, UInt8.ofNat sig.length, UInt8.ofNat (sig.length / 256)] → Served p lib post v) :
    Served p lib post t := by
  obtain ⟨read, write⟩ := ses.stack own
  have field : readLE t.mem (obj + 28#64) 4 = word 1 := script.field
  have body0 := body
  obtain ⟨⟨pc, top, live⟩, work, trail, slots⟩ := body
  obtain ⟨pc, r, m0⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨w, path, call, zero⟩ := pushWide (ses.code work) top live
    (field_access read align 28#64 4 (by decide) (by decide)) field operand.read operand.even
    small (operand.now trail).first (operand.now trail).last
  refine .code path (pushSlide ses frame gap body0 script (by simp [scriptBlocks_none]) call
    (by decide) zero fun v body script => ?_)
  have field : readLE v.mem (obj + 28#64) 4 = word 1 := script.field
  obtain ⟨⟨pc, top, live⟩, work, trail, slots⟩ := body
  obtain ⟨pc, r, m1⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨x, path, pc, top2, mem, regs⟩ := pushWideStore (ses.code work) live read write align
    field
  have part : Part (obj + 1#64, 2) (obj, 32) := .at_ (s := (obj, 32)) _ 2 (by norm_num)
  have part28 : Part (obj + 28#64, 4) (obj, 32) := .at_ (s := (obj, 32)) _ 4 (by norm_num)
  have keep : Changes [(obj + 28#64, 4), (obj + word [b].length, 2)] m1 x.mem := by
    rw [mem]
    exact ((Changes.store (base := obj + 28#64) (size := 4) (off := 0) (by simp) (by decide)
      (by simp) _ _).trans (.store (base := obj + 1#64) (size := 2) (off := 0) (by simp [word])
        (by decide) (by simp) _ _)).trans (.store (base := obj + 1#64) (size := 2) (off := 1)
          (by simp [word]) (by decide) (by rw [BitVec.add_assoc]; rfl) _ _)
  have both {P : Word × Nat → Prop} (one : P (obj + 28#64, 4)) (two : P (obj + 1#64, 2)) :
      ∀ q ∈ [(obj + 28#64, 4), (obj + word [b].length, 2)], P q := by simp [one, two, word]
  have inside := both (P := fun q => ∃ r ∈ S :: mine, Part q r)
    ⟨S, by simp, part28.trans own⟩ ⟨S, by simp, part.trans own⟩
  refine .code path (next x _ _ _ ⟨⟨pc, top2.trans top, regs⟩, work.changes keep inside,
    trail.changes keep (fun q mem => work.owned (inside q mem))
      (both ⟨_, by simp [pushRanges], part28⟩ ⟨_, by simp [pushRanges], part⟩),
    slots.changes keep (lo := 40) (n := 88) (Clear.apart (r := (sp + 40#64, 88))
      (both ((object_apart gap).mono part28) ((object_apart gap).mono part)))
      (by simp [pushSaved])⟩ ?_)
  refine script.append (new := [UInt8.ofNat sig.length, UInt8.ofNat (sig.length / 256)])
    (.inl ⟨rfl, by simp⟩) (by simp) keep ?_ ?_
  · rw [mem, StackReads.skip 2#64 28#64 (by decide), StackReads.skip 1#64 28#64 (by decide),
      StackReads.four]
    rfl
  · rw [mem]
    refine List.ext_getElem rfl fun i lt _ => ?_
    have : i < 2 := lt
    interval_cases i
    · have far : obj + 1#64 - (obj + 2#64) = 18446744073709551615#64 := by
        rw [← BitVec.sub_sub, BitVec.add_comm obj, BitVec.add_sub_cancel]
        rfl
      refine congrArg UInt8.ofBitVec ?_
      simp [storeLE, word, far]
    · change UInt8.ofBitVec (storeLE 1 _ (obj + 2#64) (word sig.length >>> 8)
        (obj + word 1 + word 1)) = UInt8.ofNat (sig.length / 256)
      rw [show obj + word 1 + word 1 = obj + 2#64 by rw [BitVec.add_assoc]; rfl]
      refine congrArg UInt8.ofBitVec ?_
      simp only [storeLE, BitVec.sub_self, Nat.mul_zero, Nat.zero_lt_one,
        ↓reduceIte, BitVec.ushiftRight_zero, BitVec.toNat_ofNat, Nat.zero_mod]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Counts.value (by omega), Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]

/-- The function writes the reference push of a vector. The vector may lie
in the caller's frame. -/
theorem pushVector (ses : Session p H lib S base cell) (frame : StackFrame S 4224 128 sp)
    (call : Calling (sp + 128#64) g m push back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine (k + 1)) (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32))
    (script : HeapScript u.mem obj obj 0 [])
    (operand : BytesInput p H u.mem (pushRanges sp obj) vec ptr sig)
    (small : sig.length ≤ 20000) (dst : u.regs 10 = obj) (from_ : u.regs 11 = vec)
    (next : ∀ v d c, CallSite (sp + 128#64) g back v → v.regs 10 = obj →
      Extended H S base u.mem v.mem mine (pushRanges sp obj) k obj d c
        (Script.pushEncoding sig) → Served p lib post v) :
    Served p lib post u := by
  have read : Span p.readable obj 32 := (ses.stack own).1
  have code := ses.code work
  have seen := frame.seen ses work
  have link := call.link
  have top := call.top
  have field : readLE u.mem (obj + 28#64) 4 = word 0 := script.field
  have gapv : Apart (sp - BitVec.ofNat 64 4224, 4352) (vec, 16) :=
    operand.clear _ List.mem_cons_self
  have plain : pushLive g vec obj cell =
      pushLive (pushBusy g (g 9) (g 19) (g 20)) vec obj cell := by
    funext j
    unfold pushLive
    split <;> first | rfl | (unfold pushBusy; split <;> rfl)
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  obtain ⟨t, path, heap, ⟨le, state⟩ | ⟨gt, le, state⟩ | ⟨gt, state⟩⟩ := pushEnter code
    (frame.room ses) top kept link seen dst from_
    (field_access read align 28#64 4 (by decide) (by decide)) (gap.reads.field 28 4 (by norm_num))
    field operand.read operand.even gapv.reads operand.first operand.last
    (by decide) (by omega)
  · refine .code path (pushByte (b := UInt8.ofNat sig.length) (bytes := []) ses frame work .start
      align own gap script (by decide) state.call (by decide) state.keep state.saved state.dst
      state.place state.src (by decide) state.byte fun v body script => ?_)
    rw [plain] at body
    refine pushRest ses frame align own gap (.inl rfl) body script (by simp) operand
      (by unfold slack heapLimit; simp; omega) even fun v d c site result ext =>
        next v d c site result ?_
    simpa [Script.pushEncoding, show sig.length < 76 by omega] using ext
  · refine .code path (pushByte (b := 76) (bytes := []) ses frame work .start align own gap script
      (by decide) state.call (by decide) state.keep state.saved state.dst state.place state.src
      (by decide) state.byte fun v body script => pushOne ses frame align own gap body script
        operand fun v body script => ?_)
    rw [plain] at body
    refine pushRest ses frame align own gap (.inr rfl) body script (by simp) operand
      (by unfold slack heapLimit; simp; omega) even fun v d c site result ext =>
        next v d c site result ?_
    simpa [Script.pushEncoding, show ¬sig.length < 76 by omega, le] using ext
  · refine .code path (pushByte (b := 77) (bytes := []) ses frame work .start align own gap script
      (by decide) state.call (by decide) state.keep state.saved state.dst state.place state.src
      (by decide) state.byte fun v body script => pushTwo ses frame align own gap body script
        operand (by omega) fun v x y z body script => ?_)
    refine pushRest ses frame align own gap (.inl rfl) body script (by simp) operand
      (by unfold slack heapLimit; simp; omega) even fun v d c site result ext =>
        next v d c site result ?_
    simpa [Script.pushEncoding, show ¬sig.length < 76 by omega, show ¬sig.length ≤ 255 by omega,
      show sig.length ≤ 65535 by omega] using ext

/-- The function writes the reference push of the signature. -/
theorem pushSignature (ses : Session p H lib S base cell) (frame : StackFrame S 4224 128 sp)
    (call : Calling (sp + 128#64) g m push back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine (k + 1)) (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32))
    (script : HeapScript u.mem obj obj 0 []) (operand : Operand p H S base vec ptr sig)
    (small : sig.length ≤ 20000) (dst : u.regs 10 = obj) (from_ : u.regs 11 = vec)
    (next : ∀ v d c, CallSite (sp + 128#64) g back v → v.regs 10 = obj →
      Extended H S base u.mem v.mem mine (pushRanges sp obj) k obj d c
        (Script.pushEncoding sig) → Served p lib post v) :
    Served p lib post u :=
  pushVector ses frame call even work align own gap script
    (operand.input work (List.forall_mem_cons.mpr
      ⟨frame.inside, List.forall_mem_singleton.mpr own⟩)) small dst from_ next

/-- Short bytes are pushed behind the bytes that a script already has. The
script stays inline. -/
theorem pushInline (ses : Session p H lib S base cell) (frame : StackFrame S 4224 128 sp)
    (call : Calling (sp + 128#64) g m push back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine k) (align : obj.toNat % 8 = 0)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4352) (obj, 32))
    (script : HeapScript u.mem obj obj 0 bytes) (few : bytes.length ≤ 2)
    (operand : Operand p H S base vec ptr sig) (short : bytes.length + 1 + sig.length ≤ 28)
    (dst : u.regs 10 = obj) (from_ : u.regs 11 = vec)
    (next : ∀ v, CallSite (sp + 128#64) g back v → v.regs 10 = obj →
      HeapScript v.mem obj obj 0 (bytes ++ Script.pushEncoding sig) →
      HeapWork H S base v.mem mine k → HeapTrail H (pushRanges sp obj) u.mem v.mem [] →
      Served p lib post v) :
    Served p lib post u := by
  have input := operand.input (rs := pushRanges sp obj) work (List.forall_mem_cons.mpr
    ⟨frame.inside, List.forall_mem_singleton.mpr own⟩)
  have read : Span p.readable obj 32 := (ses.stack own).1
  have code := ses.code work
  have seen := frame.seen ses work
  have link := call.link
  have top := call.top
  have field : readLE u.mem (obj + 28#64) 4 = word bytes.length := script.field
  have gapv : Apart (sp - BitVec.ofNat 64 4224, 4352) (vec, 16) := operand.away.mono frame.inside
  have plain : pushLive g vec obj cell =
      pushLive (pushBusy g (g 9) (g 19) (g 20)) vec obj cell := by
    funext j
    unfold pushLive
    split <;> first | rfl | (unfold pushBusy; split <;> rfl)
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  obtain ⟨t, path, heap, ⟨-, state⟩ | ⟨gt, -⟩ | ⟨gt, -⟩⟩ := pushEnter code
    (frame.room ses) top kept link seen dst from_
    (field_access read align 28#64 4 (by decide) (by decide)) (gap.reads.field 28 4 (by norm_num))
    field operand.read operand.even gapv.reads input.first input.last (by omega) (by omega)
  rotate_left
  · omega
  · omega
  refine .code path (pushByte (b := UInt8.ofNat sig.length) ses frame work .start
    align own gap script (by omega) state.call (by decide) state.keep state.saved state.dst
    state.place state.src (by decide) state.byte fun v body script => ?_)
  rw [plain] at body
  have code : bytes ++ Script.pushEncoding sig = bytes ++ [UInt8.ofNat sig.length] ++ sig := by
    simp [Script.pushEncoding, show sig.length < 76 by omega]
  rw [code] at next
  have long : (bytes ++ [UInt8.ofNat sig.length]).length = bytes.length + 1 := by simp
  have field : readLE v.mem (obj + 28#64) 4 = word (bytes ++ [UInt8.ofNat sig.length]).length :=
    script.field
  have body0 := body
  obtain ⟨⟨pc, top, live⟩, work, trail, slots⟩ := body
  obtain ⟨pc, r, m0⟩ := v
  dsimp only at *
  subst pc
  obtain ⟨w, path, ⟨fits, call, zero⟩ | ⟨big, -⟩⟩ :=
    pushReserve (ses.code work) 82 (.inl rfl) top live
      (field_access read align 28#64 4 (by decide) (by decide)) field operand.read operand.even
      (input.now trail).first (input.now trail).last (by omega) operand.small
  · rw [pushCopy_busy] at call
    refine .code path (pushSlide ses frame gap body0 script (by simp [scriptBlocks_none]) call
      (by decide) zero fun v body script => ?_)
    exact pushFinish (data := obj) (cap := 0) ses frame align own gap body
      (by simp [scriptBlocks_none]) script (by omega) (.inl ⟨rfl, fits⟩) input even next
  · omega

end BtcLean.Impl.ISA.RV64.CoreSpend
