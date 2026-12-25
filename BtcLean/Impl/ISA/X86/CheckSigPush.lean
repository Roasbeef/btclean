import BtcLean.Impl.ISA.HeapScriptAppend
import BtcLean.Impl.ISA.X86.BytesInput
import BtcLean.Impl.ISA.X86.CheckSigInsert
import BtcLean.Impl.ISA.X86.CheckSigPushCopy
import BtcLean.Impl.ISA.X86.CheckSigPushLength
import BtcLean.Script.Interpreter.FindAndDelete

/-!
  # Serializing the signature as a push on x86-64

  This is the whole call of CScript << vector on an empty script. Legacy
  signature hashing deletes the resulting push from the script code.

  Checked claims:
  * The object ends with exactly the reference push of the signature.
  * The same push goes behind up to two bytes that are already there.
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
  {base m start : Memory} {fs sp back data obj vec ptr : Word} {mine news : List (Word × Nat)}
  {k cap : Nat} {g : Nat → Word} {u t : State} {post : State → Prop} {bytes sig : List UInt8}
  {b : UInt8}

/-- The ranges that the call may change: its stack and the object. -/
def pushRanges (sp obj : Word) : List (Word × Nat) :=
  [(sp - BitVec.ofNat 64 4224, 4304), (obj, 32)]

/-- The whole frame of the call, seen from the caller. -/
theorem pushFrame (sp : Word) {os : List (Word × Nat)}
    (fit : ∀ o ∈ os, ∃ z ∈ [((18446744073709547392#64 : Word), 4304)],
      (o.1 - z.1).toNat + o.2 ≤ z.2) :
    ∀ q ∈ spots sp os, Part q (sp - BitVec.ofNat 64 4224, 4304) := by
  intro q mem
  obtain ⟨r, own, part⟩ := spots_parts fit q mem
  obtain rfl : r = (sp + 18446744073709547392#64, 4304) := by simpa [spots] using own
  rwa [BitVec.sub_eq_add_neg]

/-- What the body keeps between its calls. -/
private structure Body (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine news : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp fs back obj pc : Word)
    (t : State) : Prop where
  pc : t.pc = pc
  top : t.regs 4 = sp
  tls : t.fsBase = fs
  df : t.directionFlag = false
  target : t.regs 3 = obj
  work : HeapWork H S base t.mem mine k
  trail : HeapTrail H (pushRanges sp obj) start t.mem news
  saved : Slots t.mem sp (pushSaved g (readLE base (fs + 40#64) 8) back)

/-- The object is not in the frame. -/
private theorem object_apart (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32)) :
    Apart (obj, 32) (sp + 8#64, 72) := by
  refine gap.symm.mono_right ?_
  rw [BitVec.sub_eq_add_neg]
  exact .offsets (by decide)

/-- One waiting byte is appended by a call from the body. -/
private theorem pushByte {heap : Memory} {off site : Word}
    (ses : Session p H lib S base fs) (frame : StackFrame S 4224 80 sp)
    (work : HeapWork H S base m mine k) (trail : HeapTrail H (pushRanges sp obj) start m news)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (script : HeapScript m obj obj 0 bytes) (short : bytes.length < 28)
    (call : Calling sp fs t.regs heap insert site t) (df : t.directionFlag = false)
    (user : site.toNat < 2 ^ 47)
    (keep : Changes (spots sp [(3, 4), (8, 8), (24, 48)]) m heap)
    (saved : Slots heap sp (pushSaved g (readLE base (fs + 40#64) 8) back))
    (target : t.regs 3 = obj) (dst : t.regs 7 = obj)
    (place : t.regs 6 = obj + word bytes.length) (src : t.regs 2 = sp + off)
    (low : off ∈ [(3 : Word), 4, 5, 6]) (byte : heap (sp + off) = b.toBitVec)
    (next : ∀ v, Body H S base start mine news k g sp fs back obj site v →
      v.regs 5 = t.regs 5 → HeapScript v.mem obj obj 0 (bytes ++ [b]) → Served p lib post v) :
    Served p lib post t := by
  have at_ : sp = sp - 64#64 + 64#64 := (BitVec.sub_add_cancel _ _).symm
  have inner : StackFrame S 4160 64 (sp - 64#64) :=
    frame.callee (taken := 64) at_ (by decide) (by decide) (by decide)
  have part : Part (sp - 64#64 - BitVec.ofNat 64 4160, 4224)
      (sp - BitVec.ofNat 64 4224, 4304) := by
    rw [BitVec.sub_sub]
    exact .head (by decide)
  have spots1 := call.changes (StackBlock.spots_cover keep
    (qs := [(3, 4), (8, 8), (24, 48), (18446744073709551608#64, 8)]) (by decide)) (by decide)
  have part1 := pushFrame sp (os := [(3, 4), (8, 8), (24, 48), (18446744073709551608#64, 8)])
    (by decide)
  have work1 := frame.changes work spots1 (by decide)
  have trail1 := trail.changes spots1 (frame.owned work (by decide)) fun q mem =>
    ⟨_, by simp [pushRanges], part1 q mem⟩
  have script1 : HeapScript t.mem obj obj 0 bytes :=
    script.after spots1 (fun q mem => (gap.mono (part1 q mem)).reads) fun q mem =>
      (gap.mono (part1 q mem)).heads le_rfl (by omega)
  have one : Changes (spots sp [(18446744073709551608#64, 8)]) heap t.mem :=
    call.changes .refl (by decide)
  have saved1 : Slots t.mem sp _ := saved.changes one (lo := 8) (n := 72)
    (StackBlock.clearSpot sp 8 72 (by decide)) (by simp [pushSaved])
  -- the slots above the callee's frame
  have above (o : Word) (n : Nat) (low : 4224 ≤ (4224#64 + o).toNat)
      (fit : (4224#64 + o).toNat + n ≤ 2 ^ 64) :
      Apart (sp - 64#64 - BitVec.ofNat 64 4160, 4224) (sp + o, n) := by
    have := Apart.behind (a := sp - 64#64 - BitVec.ofNat 64 4160) (n := n) _ low fit
    rw [show sp - 64#64 - BitVec.ofNat 64 4160 + (4224#64 + o) = sp + o by
      rw [BitVec.sub_sub, ← BitVec.add_assoc]
      exact congrArg (· + o) (BitVec.sub_add_cancel _ _)] at this
    exact this.symm
  have source : SourceByte p H t.mem (insertRanges (sp - 64#64) obj obj 0) (sp + off) b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at low
    have slot : Part (sp + off, 1) (sp - BitVec.ofNat 64 4224, 4304) := by
      rw [BitVec.sub_eq_add_neg]
      rcases low with rfl | rfl | rfl | rfl <;> exact .offsets (by decide)
    refine ⟨span_part ses.read (slot.trans frame.inside) (by norm_num),
      work1.owned ⟨S, by simp, slot.trans frame.inside⟩, ?_, ?_⟩
    · simp only [insertRanges, scriptBlocks_none, List.forall_mem_cons]
      refine ⟨?_, (gap.mono slot).symm, by simp⟩
      rcases low with rfl | rfl | rfl | rfl <;> exact above _ _ (by decide) (by decide)
    · rw [← byte]
      refine one _ (outside_iff.mpr fun r mem hit => ?_)
      have : Apart (sp + 18446744073709551608#64, 8) (sp + off, 1) := by
        rcases low with rfl | rfl | rfl | rfl <;>
          exact .of_reads (DisjointRead.atOffsets (count := 1) sp (by decide))
      obtain rfl : r = (sp + 18446744073709551608#64, 8) := by simpa [spots] using mem
      exact this _ hit (by simp [Hits])
  refine appendShort ses inner (at_ ▸ call) df user work1 own (gap.mono part) script1 short dst
    place src source fun v site script work trail => ?_
  have kept := site.kept
  rw [calleeSaved_all] at kept
  refine next v ⟨site.pc, site.top.trans at_.symm, site.tls, site.direction,
    kept.1.trans target, work, ?_, ?_⟩ kept.2.1 script
  · refine trail1.trans trail fun q mem => ?_
    simp only [insertRanges, scriptBlocks_none, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, by simp [pushRanges], part⟩
    · exact ⟨_, by simp [pushRanges], .refl⟩
  · refine saved1.keeps trail.keeps (lo := 8) (n := 72)
      (work1.owned ⟨S, by simp, frame.slot 8 72 (by decide)⟩) ?_ (by simp [pushSaved])
    refine Clear.apart (r := (sp + 8#64, 72)) ?_
    simp only [insertRanges, scriptBlocks_none, List.forall_mem_cons]
    exact ⟨above _ _ (by decide) (by decide), object_apart gap, by simp⟩

/-- Changes below the stack pointer keep the body's facts. -/
private theorem Body.below {pc : Word} {v : State} (frame : StackFrame S 4224 80 sp)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (body : Body H S base start mine news k g sp fs back obj pc t)
    (script : HeapScript t.mem obj data cap bytes) (known : ∀ r ∈ scriptBlocks data cap, r ∈ mine)
    (keep : Changes (spots sp [(18446744073709547512#64, 4104)]) t.mem v.mem) :
    HeapWork H S base v.mem mine k ∧ HeapTrail H (pushRanges sp obj) start v.mem news ∧
      Slots v.mem sp (pushSaved g (readLE base (fs + 40#64) 8) back) ∧
      HeapScript v.mem obj data cap bytes := by
  have part := pushFrame sp (os := [(18446744073709547512#64, 4104)]) (by decide)
  refine ⟨frame.changes body.work keep (by decide),
    body.trail.changes keep (frame.owned body.work (by decide)) fun q mem =>
      ⟨_, by simp [pushRanges], part q mem⟩,
    body.saved.changes keep (lo := 8) (n := 72) (StackBlock.clearSpot sp 8 72 (by decide))
      (by simp [pushSaved]),
    script.after keep (fun q mem => (gap.mono (part q mem)).reads) fun q mem => ?_⟩
  rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
  · exact (gap.mono (part q mem)).heads le_rfl (by omega)
  · exact ((body.work.away (data, cap) (known _ (by simp [scriptBlocks_some some]))).mono_right
      ((part q mem).trans frame.inside)).symm.heads le_rfl block.fits

/-- memmove shifts nothing, and the body goes on. -/
private theorem pushSlide {pc site : Word} {w : State} (ses : Session p H lib S base fs)
    (frame : StackFrame S 4224 80 sp) (own : Part (obj, 32) S)
    (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (body : Body H S base start mine news k g sp fs back obj pc t)
    (script : HeapScript t.mem obj data cap bytes) (known : ∀ r ∈ scriptBlocks data cap, r ∈ mine)
    (call : Calling sp fs w.regs t.mem (HeapService.move).base site w)
    (df : w.directionFlag = false) (user : site.toNat < 2 ^ 47) (zero : w.regs 2 = 0)
    (target : w.regs 3 = obj)
    (next : ∀ v, Body H S base start mine news k g sp fs back obj site v →
      (∀ j ∈ calleeSaved, v.regs j = w.regs j) → HeapScript v.mem obj data cap bytes →
      Served p lib post v) :
    Served p lib post w := by
  have link := call.changes (os := [(18446744073709547512#64, 4104)]) .refl (by decide)
  obtain ⟨work1, trail1, -, -⟩ := body.below frame own gap script known link
  refine slide ses frame (by decide) (by decide) call df user work1 trail1
    ⟨_, List.mem_cons_self, ?_⟩ zero fun v site low _ work trail => ?_
  · rw [BitVec.sub_eq_add_neg]
    exact .offsets (by decide)
  · obtain ⟨-, -, saved, script⟩ := body.below frame own gap script known (link.trans
      (StackBlock.spots_cover (os := [(18446744073709547512#64, 4096)]) low (by decide)))
    exact next v ⟨site.pc, site.top, site.tls, site.direction,
      (site.kept 3 (by simp [calleeSaved])).trans target, work, trail, saved⟩ site.kept script

/-- The copy of the signature and the return. -/
private theorem pushFinish {loc : Word}
    (ses : Session p H lib S base fs) (frame : StackFrame S 4224 80 sp)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (body : Body H S base start (scriptBlocks data cap ++ mine) news k g sp fs back obj
      (push + 150) t)
    (known : ∀ r ∈ scriptBlocks data cap, r ∈ news)
    (live : PushLive t.regs obj loc ptr sig.length) (place : loc = data + word bytes.length)
    (script : HeapScript t.mem obj data cap bytes)
    (fits : ScriptFits cap (bytes.length + sig.length))
    (operand : BytesInput p H start (pushRanges sp obj) vec ptr sig) (user : back.toNat < 2 ^ 47)
    (next : ∀ v, CallSite (sp + 80#64) fs g back v → v.regs 0 = obj →
      HeapScript v.mem obj data cap (bytes ++ sig) →
      HeapWork H S base v.mem (scriptBlocks data cap ++ mine) k →
      HeapTrail H (pushRanges sp obj) start v.mem news → Served p lib post v) :
    Served p lib post t := by
  have room := frame.room ses (by decide)
  have write : UserSpan p.writable obj 32 := span_part ses.write own (by norm_num)
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  obtain ⟨pc, top, tls, df, target, work, trail, saved⟩ := body
  obtain ⟨pc, r, f, m0, fs0⟩ := t
  dsimp only at *
  subst pc tls
  have short := script.short
  have small := operand.small
  have total : sizeField cap (bytes.length + sig.length) =
      sizeField cap bytes.length + sig.length := by
    unfold sizeField
    split <;> omega
  have bound : sizeField cap bytes.length + sig.length < 2 ^ 32 := by
    unfold sizeField
    split <;> omega
  obtain ⟨q, mem, part⟩ := script.tail_part fits
  rw [← place] at part
  have inside : ∃ r ∈ S :: (scriptBlocks data cap ++ mine), Part (loc, sig.length) r := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨S, by simp, part.trans own⟩
    · exact ⟨q, by simp [mem], part⟩
  have writeLoc : UserSpan p.writable loc sig.length :=
    ses.writable work (r := (loc, sig.length)) inside (by dsimp only; omega)
  have listed : ∃ r ∈ pushRanges sp obj ++ news, Part (loc, sig.length) r := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, by simp [pushRanges], part⟩
    · exact ⟨q, by simp [known q mem], part⟩
  have away : Apart (loc, sig.length) (ptr, sig.length) :=
    (operand.later trail (List.forall_mem_singleton.mpr listed)).clearData _
      (List.mem_singleton_self _)
  obtain ⟨-, t1, path1, pc1, tls1, mem1, live1, index, length, top1⟩ := pushCount (f := f)
    (fs := fs0) (ses.code work) live read write script.field (by omega)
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
  obtain ⟨t2, path2, pc2, tls2, copied, regs2⟩ : ∃ t2, CheckedTrace p t1 t2 ∧
      t2.pc = push + 194 ∧ t2.fsBase = fs0 ∧
      ByteCopy t1.mem t2.mem loc ptr sig.length sig.length ∧
      ∀ j ∈ [3, 4], t2.regs j = t1.regs j := by
    by_cases none : sig.length = 0
    · refine ⟨t1, .refl, pc1.trans (ite_eq_left none), tls1, ?_, fun _ _ => rfl⟩
      rw [none]
      exact .start
    · obtain ⟨pc1', r1, f1, m1, fs1⟩ := t1
      obtain rfl : pc1' = push + 176 := pc1.trans (ite_eq_right none)
      obtain rfl : fs1 = fs0 := tls1
      obtain ⟨-, t2, path, rest⟩ := pushLoop (f := f1) (fs := fs1) (ses.code work1) live1.first
        live1.place index length (by omega) (by omega) operand.readData writeLoc away.reads
      exact ⟨t2, path, rest⟩
  have c2 : Changes [(obj + 28#64, 4), (loc, sig.length)] m0 t2.mem :=
    c1.trans (copied.changes.mono (by simp))
  have work2 := work.changes c2 insideAll
  have trail2 := trail.changes c2 (fun q mem => work.owned (insideAll q mem)) listedAll
  have apart (some : 28 < cap) : Apart (data, cap) S :=
    work.away _ (by simp [scriptBlocks_some some])
  have gapObj := object_apart gap
  have saved2 : Slots t2.mem sp _ := saved.changes c2 (lo := 8) (n := 72)
    (Clear.apart (r := (sp + 8#64, 72)) (both (gapObj.mono obj28) (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact gapObj.mono part
      · exact ((work.away q (List.mem_append_left _ mem)).mono part).mono_right
          (frame.slot 8 72 (by decide)))))
    (by simp [pushSaved])
  have script2 : HeapScript t2.mem obj data cap (bytes ++ sig) := by
    refine script.append fits (fun some => (apart some).mono_right own) (place ▸ c2) ?_ ?_
    · have far := script.tail_field fits fun some => (apart some).mono_right own
      rw [← place] at far
      rw [copied.changes.read (.single far.reads), mem1, StackReads.four,
        Counts.low (n := sizeField cap (bytes.length + sig.length)) (by omega)]
    · rw [← place, copied.argument (by omega)]
      exact (operand.now trail1).data
  obtain ⟨pc3, r3, f3, m3, fs3⟩ := t2
  dsimp only at *
  subst pc2 tls2
  simp only [List.forall_mem_cons] at regs2
  obtain ⟨-, t4, path4, pc4, top4, regs4, tls4, mem4, result⟩ := pushLeave (f := f3) (g := g)
    (ses.code work2) room (regs2.2.1.trans (top1.trans top)) (regs2.1.trans live1.obj) ses.tls
    (ses.canary work2) saved2 user
  have path : CheckedTrace p _ t4 := path1.trans (path2.trans path4)
  refine .code path (next t4 ⟨pc4, top4, regs4, tls4, ?_⟩ result
    (mem4 ▸ script2) (mem4 ▸ work2) (mem4 ▸ trail2))
  exact path.direction.trans df

/-- Everything after the length bytes. -/
private theorem pushRest (ses : Session p H lib S base fs) (frame : StackFrame S 4224 80 sp)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (body : Body H S base start mine [] (k + 1) g sp fs back obj (push + 90) t)
    (vector : t.regs 5 = vec) (script : HeapScript t.mem obj obj 0 bytes)
    (short : bytes.length ≤ 3) (operand : BytesInput p H start (pushRanges sp obj) vec ptr sig)
    (limit : slack (bytes.length + sig.length) ≤ heapLimit) (user : back.toNat < 2 ^ 47)
    (next : ∀ v d c, CallSite (sp + 80#64) fs g back v → v.regs 0 = obj →
      Extended H S base start v.mem mine (pushRanges sp obj) k obj d c (bytes ++ sig) →
      Served p lib post v) :
    Served p lib post t := by
  have room := frame.room ses (by decide)
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have small := operand.small
  have field : readLE t.mem (obj + 28#64) 4 = word bytes.length := script.field
  have body0 := body
  obtain ⟨pc, top, tls, df, target, work, trail, saved⟩ := body
  obtain ⟨pc, r, f, m0, fs0⟩ := t
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, ⟨fits, call, live, zero⟩ | ⟨big, call, live, length, dst, want⟩⟩ :=
    pushReserve (f := f) (fs := fs0) (ses.code work) room top target vector
      (read.field 28 4 (by decide)) field operand.read (operand.now trail).first
      (operand.now trail).last short small
  · refine .code path (pushSlide ses frame own gap body0 script (by simp [scriptBlocks_none]) call
      (path.direction.trans df) (by decide) zero live.obj fun v body kept script => ?_)
    rw [calleeSaved_all] at kept
    obtain ⟨k3, k5, k12, -, k14, k15⟩ := kept
    refine pushFinish (data := obj) (cap := 0) ses frame own gap
      { body with work := body.work.fewer } (by simp [scriptBlocks_none])
      ⟨k3.trans live.obj, k5.trans live.place, k12.trans live.first, k14.trans live.count,
        k15.trans live.last⟩ rfl script (.inl ⟨rfl, fits⟩) operand user
      fun v site result script work trail => next v obj 0 site result ⟨script, work, trail⟩
  · have link := call.changes (os := [(18446744073709547512#64, 4104)]) .refl (by decide)
    obtain ⟨work1, trail1, saved1, script1⟩ :=
      body0.below frame own gap script (by simp [scriptBlocks_none]) link
    have at_ : sp = sp - 48#64 + 48#64 := (BitVec.sub_add_cancel _ _).symm
    have inner : StackFrame S 4112 48 (sp - 48#64) :=
      frame.callee (taken := 48) at_ (by decide) (by decide) (by decide)
    have part : Part (sp - 48#64 - BitVec.ofNat 64 4112, 4160)
        (sp - BitVec.ofNat 64 4224, 4304) := by
      rw [BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      exact .offsets (by decide)
    have above : Apart (sp - 48#64 - BitVec.ofNat 64 4112, 4160) (sp + 8#64, 72) := by
      have := Apart.behind (a := sp - 48#64 - BitVec.ofNat 64 4112) (n := 72) (k := 4160)
        4168#64 (by decide) (by decide)
      rw [show sp - 48#64 - BitVec.ofNat 64 4112 + 4168#64 = sp + 8#64 by
        rw [BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at this
      exact this.symm
    have large : 28 < slack (bytes.length + sig.length) := by unfold slack; omega
    refine .code path (growScript (data := obj) (cap := 0) ses inner (at_ ▸ call)
      (path.direction.trans df) (by decide) work1 own (gap.mono part) script1 dst want large limit
      (by unfold slack; omega) fun v d site grown => ?_)
    have saved2 : Slots v.mem sp (pushSaved g (readLE base (fs0 + 40#64) 8) back) := by
      refine saved1.keeps grown.trail.keeps (lo := 8) (n := 72)
        (work1.owned ⟨S, by simp, frame.slot 8 72 (by decide)⟩) ?_ (by simp [pushSaved])
      refine Clear.apart (r := (sp + 8#64, 72)) ?_
      simp only [growRanges, scriptBlocks_none, List.forall_mem_cons]
      exact ⟨above, object_apart gap, by simp⟩
    have trail2 := trail1.trans grown.trail fun q mem => by
      simp only [growRanges, scriptBlocks_none, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, by simp [pushRanges], part⟩
      · exact ⟨_, by simp [pushRanges], .refl⟩
    have kept := site.kept
    rw [calleeSaved_all] at kept
    obtain ⟨k3, k5, k12, k13, k14, k15⟩ := kept
    have body2 : Body H S base start ((d, slack (bytes.length + sig.length)) :: mine)
        [(d, slack (bytes.length + sig.length))] k g sp fs0 back obj (push + 494) v :=
      ⟨site.pc, site.top.trans at_.symm, site.tls, site.direction, k3.trans live.obj, grown.work,
        trail2, saved2⟩
    have blocks := scriptBlocks_some (data := d) large
    have block : ScriptBlock v.mem obj d (slack (bytes.length + sig.length)) bytes.length := by
      rcases grown.script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
      · omega
      · exact block
    have body3 := body2
    obtain ⟨pc, top, tls, df2, -, work2, -, -⟩ := body2
    have script2 := grown.script
    obtain ⟨pc, r2, f2, m2, fs2⟩ := v
    dsimp only at *
    subst pc tls
    obtain ⟨-, x, path2, call, live2, zero⟩ := pushGrown (f := f2) (fs := fs2) (n := sig.length)
      (ptr := ptr) (ses.code work2) room top
      ⟨k3.trans live.obj, k5.trans live.place, k12.trans live.first, k14.trans live.count,
        k15.trans live.last⟩ (k13.trans length) read block small
    refine .code path2 (pushSlide ses frame own gap body3 script2 (by simp [blocks]) call
      (path2.direction.trans df2) (by decide) zero live2.obj fun v body kept script => ?_)
    rw [calleeSaved_all] at kept
    obtain ⟨k3, k5, k12, -, k14, k15⟩ := kept
    refine pushFinish (data := d) (cap := slack (bytes.length + sig.length)) (mine := mine) ses
      frame own gap { body with work := by rw [blocks]; exact body.work } (by simp [blocks])
      ⟨k3.trans live2.obj, k5.trans live2.place, k12.trans live2.first, k14.trans live2.count,
        k15.trans live2.last⟩ rfl script (.inr ⟨large, by unfold slack; omega⟩) operand user
      fun v site result script work trail => next v d _ site result ⟨script, work, ?_⟩
    rwa [blocks]

/-- One length byte follows the opcode 0x4c. -/
private theorem pushOne (ses : Session p H lib S base fs) (frame : StackFrame S 4224 80 sp)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (body : Body H S base start mine [] k g sp fs back obj (push + 317) t)
    (vector : t.regs 5 = vec) (script : HeapScript t.mem obj obj 0 [b])
    (operand : BytesInput p H start (pushRanges sp obj) vec ptr sig)
    (next : ∀ v, Body H S base start mine [] k g sp fs back obj (push + 90) v →
      v.regs 5 = vec → HeapScript v.mem obj obj 0 [b, UInt8.ofNat sig.length] →
      Served p lib post v) :
    Served p lib post t := by
  have room := frame.room ses (by decide)
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have field : readLE t.mem (obj + 28#64) 4 = word 1 := script.field
  obtain ⟨pc, top, tls, df, target, work, trail, saved⟩ := body
  obtain ⟨pc, r, f, m0, fs0⟩ := t
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, heap, call, target2, vector2, dst, place, src, byte, keep⟩ := pushLength
    (f := f) (fs := fs0) (ses.code work) room top target vector (read.field 28 4 (by decide))
    (gap.reads.field 28 4 (by norm_num)) field operand.read (operand.now trail).first
    (operand.now trail).last
  refine .code path (pushByte (b := UInt8.ofNat sig.length) (bytes := [b]) ses frame work trail
    own gap script (by simp) call (path.direction.trans df) (by decide)
    (StackBlock.spots_cover keep (by decide))
    (saved.changes keep (lo := 8) (n := 72) (StackBlock.clearSpot sp 8 72 (by decide))
      (by simp [pushSaved])) target2 dst place src (by decide) byte
    fun v body vector script => ?_)
  obtain ⟨pc, top, tls, df2, target, work, trail, saved⟩ := body
  obtain ⟨pc, r, f, m0, fs0⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, x, path, rfl⟩ := pushJoin (r := r) (f := f) (fs := fs0) (ses.code work)
  exact .code path (next _ ⟨rfl, top, rfl, path.direction.trans df2, target, work, trail, saved⟩
    (vector.trans vector2) script)

/-- Two length bytes follow the opcode 0x4d. -/
private theorem pushTwo (ses : Session p H lib S base fs) (frame : StackFrame S 4224 80 sp)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (body : Body H S base start mine [] k g sp fs back obj (push + 429) t)
    (vector : t.regs 5 = vec) (script : HeapScript t.mem obj obj 0 [b])
    (operand : BytesInput p H start (pushRanges sp obj) vec ptr sig)
    (next : ∀ v, Body H S base start mine [] k g sp fs back obj (push + 90) v →
      v.regs 5 = vec → HeapScript v.mem obj obj 0
        [b, UInt8.ofNat sig.length, UInt8.ofNat (sig.length / 256)] → Served p lib post v) :
    Served p lib post t := by
  have room := frame.room ses (by decide)
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have write : UserSpan p.writable obj 32 := span_part ses.write own (by norm_num)
  have field : readLE t.mem (obj + 28#64) 4 = word 1 := script.field
  have body0 := body
  obtain ⟨pc, top, tls, df, target, work, trail, saved⟩ := body
  obtain ⟨pc, r, f, m0, fs0⟩ := t
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, call, target2, vector2, place, length, zero⟩ := pushWide (f := f)
    (fs := fs0) (ses.code work) room top target vector (read.field 28 4 (by decide)) field
    operand.read (operand.now trail).first (operand.now trail).last
  refine .code path (pushSlide ses frame own gap body0 script (by simp [scriptBlocks_none]) call
    (path.direction.trans df) (by decide) zero target2 fun v body kept script => ?_)
  have field : readLE v.mem (obj + 28#64) 4 = word 1 := script.field
  rw [calleeSaved_all] at kept
  obtain ⟨-, k5, k12, k13, -, -⟩ := kept
  obtain ⟨pc, top, tls, df2, target, work, trail, saved⟩ := body
  obtain ⟨pc, r, f, m1, fs0⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, x, path, pc, tls, mem, regs⟩ := pushWideStore (f := f) (fs := fs0) (ses.code work)
    target (k12.trans place) (k13.trans length) read write field
  have part : Part (obj + 1#64, 2) (obj, 32) := .at_ (s := (obj, 32)) _ 2 (by norm_num)
  have part28 : Part (obj + 28#64, 4) (obj, 32) := .at_ (s := (obj, 32)) _ 4 (by norm_num)
  have keep : Changes [(obj + 28#64, 4), (obj + word [b].length, 2)] m1 x.mem := by
    rw [mem]
    exact (Changes.store (base := obj + 28#64) (size := 4) (off := 0) (by simp) (by decide)
      (by simp) _ _).trans (.store (base := obj + 1#64) (size := 2) (off := 0) (by simp [word])
        (by decide) (by simp) _ _)
  have both {P : Word × Nat → Prop} (one : P (obj + 28#64, 4)) (two : P (obj + 1#64, 2)) :
      ∀ q ∈ [(obj + 28#64, 4), (obj + word [b].length, 2)], P q := by simp [one, two, word]
  have inside := both (P := fun q => ∃ r ∈ S :: mine, Part q r)
    ⟨S, by simp, part28.trans own⟩ ⟨S, by simp, part.trans own⟩
  refine .code path (next x ⟨pc, by rw [regs]; exact top, tls, path.direction.trans df2,
    by rw [regs]; exact target, work.changes keep inside,
    trail.changes keep (fun q mem => work.owned (inside q mem))
      (both ⟨_, by simp [pushRanges], part28⟩ ⟨_, by simp [pushRanges], part⟩),
    saved.changes keep (lo := 8) (n := 72) (Clear.apart (r := (sp + 8#64, 72))
      (both ((object_apart gap).mono part28) ((object_apart gap).mono part)))
      (by simp [pushSaved])⟩ (by rw [regs]; exact k5.trans vector2) ?_)
  refine script.append (new := [UInt8.ofNat sig.length, UInt8.ofNat (sig.length / 256)])
    (.inl ⟨rfl, by simp⟩) (by simp) keep ?_ ?_
  · rw [mem, StackReads.skip 1#64 28#64 (by decide), StackReads.four]
    rfl
  · rw [mem]
    have lo := storeLE_byte (n := 2) (i := 0) (storeLE 4 m1 (obj + 28#64) 3#64) (obj + 1#64)
      (word sig.length) (by decide) (by decide)
    have hi := storeLE_byte (n := 2) (i := 1) (storeLE 4 m1 (obj + 28#64) 3#64) (obj + 1#64)
      (word sig.length) (by decide) (by decide)
    refine List.ext_getElem rfl fun i lt _ => ?_
    have : i < 2 := lt
    interval_cases i
    · exact congrArg UInt8.ofBitVec (lo.trans (by simp [word]))
    · refine congrArg UInt8.ofBitVec (hi.trans ?_)
      have := operand.small
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Counts.value (by omega), Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]

/-- The function writes the reference push of a vector. The vector may lie
in the caller's frame. -/
theorem pushVector (ses : Session p H lib S base fs) (frame : StackFrame S 4224 80 sp)
    (call : Calling (sp + 80#64) fs g m push back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (work : HeapWork H S base u.mem mine (k + 1))
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (script : HeapScript u.mem obj obj 0 [])
    (operand : BytesInput p H u.mem (pushRanges sp obj) vec ptr sig)
    (small : sig.length ≤ 20000) (dst : u.regs 7 = obj) (from_ : u.regs 6 = vec)
    (next : ∀ v d c, CallSite (sp + 80#64) fs g back v → v.regs 0 = obj →
      Extended H S base u.mem v.mem mine (pushRanges sp obj) k obj d c
        (Script.pushEncoding sig) → Served p lib post v) :
    Served p lib post u := by
  have room := frame.room ses (by decide)
  have away := frame.guard ses
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have link := call.link
  have top := call.top
  have canary := ses.canary work
  have field : readLE u.mem (obj + 28#64) 4 = word 0 := script.field
  have gapv : Apart (sp - BitVec.ofNat 64 4224, 4304) (vec, 16) :=
    operand.clear _ List.mem_cons_self
  obtain ⟨pc, r, f, m1, tls⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 80#64 - 8 = sp + 72#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  obtain ⟨-, t, path, heap, ⟨le, state⟩ | ⟨gt, le, state⟩ | ⟨gt, state⟩⟩ := pushEnter (f := f)
    (ses.code work) room top kept ses.tls away canary link dst from_ (read.field 28 4 (by decide))
    (gap.reads.field 28 4 (by norm_num)) field operand.read gapv.reads operand.first
    operand.last (by decide) (by omega)
  · refine .code path (pushByte (b := UInt8.ofNat sig.length) (bytes := []) ses frame work .start
      own gap script (by decide) state.call (path.direction.trans df) (by decide) state.keep
      state.saved state.target state.dst state.place state.src (by decide) state.byte
      fun v body vector script => ?_)
    refine pushRest ses frame own gap body (vector.trans state.sig) script (by simp) operand
      (by unfold slack heapLimit; simp; omega) user fun v d c site result ext =>
        next v d c site result ?_
    simpa [Script.pushEncoding, show sig.length < 76 by omega] using ext
  · refine .code path (pushByte (b := 76) (bytes := []) ses frame work .start own gap script
      (by decide) state.call (path.direction.trans df) (by decide) state.keep state.saved
      state.target state.dst state.place state.src (by decide) state.byte
      fun v body vector script => pushOne ses frame own gap body (vector.trans state.sig) script
        operand fun v body vector script => ?_)
    refine pushRest ses frame own gap body vector script (by simp) operand
      (by unfold slack heapLimit; simp; omega) user fun v d c site result ext =>
        next v d c site result ?_
    simpa [Script.pushEncoding, show ¬sig.length < 76 by omega, le] using ext
  · refine .code path (pushByte (b := 77) (bytes := []) ses frame work .start own gap script
      (by decide) state.call (path.direction.trans df) (by decide) state.keep state.saved
      state.target state.dst state.place state.src (by decide) state.byte
      fun v body vector script => pushTwo ses frame own gap body (vector.trans state.sig) script
        operand fun v body vector script => ?_)
    refine pushRest ses frame own gap body vector script (by simp) operand
      (by unfold slack heapLimit; simp; omega) user fun v d c site result ext =>
        next v d c site result ?_
    simpa [Script.pushEncoding, show ¬sig.length < 76 by omega, show ¬sig.length ≤ 255 by omega,
      show sig.length ≤ 65535 by omega] using ext

/-- The function writes the reference push of the signature. -/
theorem pushSignature (ses : Session p H lib S base fs) (frame : StackFrame S 4224 80 sp)
    (call : Calling (sp + 80#64) fs g m push back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (work : HeapWork H S base u.mem mine (k + 1))
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (script : HeapScript u.mem obj obj 0 []) (operand : Operand p H S base vec ptr sig)
    (small : sig.length ≤ 20000) (dst : u.regs 7 = obj) (from_ : u.regs 6 = vec)
    (next : ∀ v d c, CallSite (sp + 80#64) fs g back v → v.regs 0 = obj →
      Extended H S base u.mem v.mem mine (pushRanges sp obj) k obj d c
        (Script.pushEncoding sig) → Served p lib post v) :
    Served p lib post u :=
  pushVector ses frame call df user work own gap script
    (operand.input work (List.forall_mem_cons.mpr
      ⟨frame.inside, List.forall_mem_singleton.mpr own⟩)) small dst from_ next

/-- Short bytes are pushed behind the bytes that a script already has. The
script stays inline. -/
theorem pushInline (ses : Session p H lib S base fs) (frame : StackFrame S 4224 80 sp)
    (call : Calling (sp + 80#64) fs g m push back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (work : HeapWork H S base u.mem mine k)
    (own : Part (obj, 32) S) (gap : Apart (sp - BitVec.ofNat 64 4224, 4304) (obj, 32))
    (script : HeapScript u.mem obj obj 0 bytes) (few : bytes.length ≤ 2)
    (operand : Operand p H S base vec ptr sig) (short : bytes.length + 1 + sig.length ≤ 28)
    (dst : u.regs 7 = obj) (from_ : u.regs 6 = vec)
    (next : ∀ v, CallSite (sp + 80#64) fs g back v → v.regs 0 = obj →
      HeapScript v.mem obj obj 0 (bytes ++ Script.pushEncoding sig) →
      HeapWork H S base v.mem mine k → HeapTrail H (pushRanges sp obj) u.mem v.mem [] →
      Served p lib post v) :
    Served p lib post u := by
  have input := operand.input (rs := pushRanges sp obj) work (List.forall_mem_cons.mpr
    ⟨frame.inside, List.forall_mem_singleton.mpr own⟩)
  have room := frame.room ses (by decide)
  have away := frame.guard ses
  have read : UserSpan p.readable obj 32 := span_part ses.read own (by norm_num)
  have link := call.link
  have top := call.top
  have canary := ses.canary work
  have field : readLE u.mem (obj + 28#64) 4 = word bytes.length := script.field
  have gapv : Apart (sp - BitVec.ofNat 64 4224, 4304) (vec, 16) := operand.away.mono frame.inside
  obtain ⟨pc, r, f, m1, tls⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 80#64 - 8 = sp + 72#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  obtain ⟨-, t, path, heap, ⟨-, state⟩ | ⟨gt, -⟩ | ⟨gt, -⟩⟩ := pushEnter (f := f)
    (ses.code work) room top kept ses.tls away canary link dst from_ (read.field 28 4 (by decide))
    (gap.reads.field 28 4 (by norm_num)) field operand.read gapv.reads (operand.begin work)
    (operand.finish work) (by omega) (by omega)
  rotate_left
  · omega
  · omega
  refine .code path (pushByte (b := UInt8.ofNat sig.length) ses frame work .start own gap script
    (by omega) state.call (path.direction.trans df) (by decide) state.keep state.saved state.target
    state.dst state.place state.src (by decide) state.byte fun v body vector script => ?_)
  have code : bytes ++ Script.pushEncoding sig = bytes ++ [UInt8.ofNat sig.length] ++ sig := by
    simp [Script.pushEncoding, show sig.length < 76 by omega]
  rw [code] at next
  have long : (bytes ++ [UInt8.ofNat sig.length]).length = bytes.length + 1 := by simp
  have field : readLE v.mem (obj + 28#64) 4 = word (bytes.length + 1) := long ▸ script.field
  have body0 := body
  obtain ⟨pc, top, tls, df2, target, work, trail, saved⟩ := body
  obtain ⟨pc, r, f, m0, fs0⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, ⟨fits, call, live, zero⟩ | ⟨big, -⟩⟩ :=
    pushReserve (f := f) (fs := fs0) (ses.code work) room top target (vector.trans state.sig)
      (read.field 28 4 (by decide)) field operand.read (operand.begin work) (operand.finish work)
      (by omega) operand.small
  · refine .code path (pushSlide ses frame own gap body0 script (by simp [scriptBlocks_none]) call
      (path.direction.trans df2) (by decide) zero live.obj fun v body kept script => ?_)
    rw [calleeSaved_all] at kept
    obtain ⟨k3, k5, k12, -, k14, k15⟩ := kept
    exact pushFinish (data := obj) (cap := 0) ses frame own gap body (by simp [scriptBlocks_none])
      ⟨k3.trans live.obj, k5.trans live.place, k12.trans live.first, k14.trans live.count,
        k15.trans live.last⟩ (by rw [long]) script (.inl ⟨rfl, by omega⟩) input user next
  · omega

end BtcLean.Impl.ISA.X86.CheckSig
