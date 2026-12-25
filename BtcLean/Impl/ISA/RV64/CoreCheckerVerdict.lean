import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.RV64.CoreCheckerVector
import BtcLean.Impl.ISA.RV64.CoreVerify

/-!
  # The digest and the verdict in the RV64 ECDSA checker

  Checked claims:
  * The digest function receives the original transaction and the script
    of the caller.
  * The verifier receives the digest, the key copy and the signature
    without its last byte.
  * The copy is freed and the answer of the verifier is returned.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell sp back guard a : Word}
  {checker version script table tx index cache data : Word}
  {mine : List (Word × Nat)} {k need cap : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {key body code digest : List UInt8} {last : UInt8}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

/-- The input index as the 32-bit argument of the digest function. -/
def indexArgument (index : Word) : Word := (index.truncate 32).signExtend 64

/-- The condition on the digest call. The callee writes `digest` to the
frame of the checker. It may use the stack below the checker and `need`
storage requests. -/
def DigestCall (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base : Memory) (k need : Nat)
    (sp script tx index amount version cache : Word) (mine : List (Word × Nat))
    (data : Word) (cap : Nat) (code : List UInt8) (last : UInt8) (digest : List UInt8) : Prop :=
  ∀ u m b (q : Nat → Word),
    Calling sp q m coreRV64SignatureHashBase (checkRule + 316) u →
    u.regs 10 = sp + 32#64 → u.regs 11 = script → u.regs 12 = tx →
    u.regs 13 = indexArgument index → u.regs 14 = last.toBitVec.zeroExtend 64 →
    u.regs 15 = amount → u.regs 16 = version → u.regs 17 = cache →
    HeapWork H S base u.mem (b :: mine) (k + need) → HeapScript u.mem script data cap code →
    (∀ v, CallSite sp q (checkRule + 316) v →
      ShaReply.argument v.mem (sp + 32#64) 32 = digest →
      H.Keeps [(sp - 61440#64, 61440), (sp + 32#64, 32)] u.mem v.mem →
      HeapWork H S base v.mem (b :: mine) k → Served p lib post v) →
    Served p lib post u

/-- The last byte leaves the vector. -/
private theorem shorten (frame : StackFrame S 61440 224 sp)
    (h : CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key u.mem)
    (small : key.length ≤ 65) (short : body.length < 2 ^ 29) (full : Filled sp a body last u) :
    let heap := storeLE 8 (storeLE 8 u.mem (sp + 16#64) (a + word (body.length + 1)))
      (sp + 16#64) (a + word (body.length + 1) + 18446744073709551615#64)
    CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key heap ∧
      Shortened sp a body heap := by
  intro heap
  have keep : Changes (spots sp [(16, 8)]) u.mem heap := by
    refine (StackBlock.spotStore (r := (16, 8)) (by simp) (by decide) _ _).trans
      (StackBlock.spotStore (r := (16, 8)) (by simp) (by decide) _ _)
  have low : ∀ r ∈ spots sp [((16, 8) : Word × Nat)], Part r (checkLow sp) := fun r mem => by
    obtain rfl : r = (sp + 16, 8) := by simpa [spots] using mem
    exact checkLow_slot _ _ (by decide)
  refine ⟨h.touch frame small keep fun r mem => .inl (low r mem), full.some, ?_, ?_, ?_, ?_⟩
  · exact (keep.read (StackBlock.clearSpot sp 8 8 (by decide))).trans full.first
  · refine (X86.StackReads.eight _ _ _).trans ?_
    rw [BitVec.add_assoc]
    exact congrArg (a + ·) (less_word (k := 1) (by omega))
  · exact (keep.read (StackBlock.clearSpot sp 24 8 (by decide))).trans full.stop
  · have old : ShaReply.argument u.mem a (word body.length) = body := by
      have := slice_append u.mem a (n := body.length) (k := 1) (by omega)
      rw [full.bytes, slice_one] at this
      exact (List.append_inj_left' this rfl).symm
    refine (keep.argument ?_).trans old
    rw [X86.Counts.value (by omega)]
    refine Clear.apart (r := (a, body.length)) fun r mem => ?_
    exact ((((h.work.away (a, body.length + 1) (by simp)).mono (.head (Nat.le_succ _))).mono_right
      frame.inside).mono_right ((low r mem).trans checkLow_range)).symm

/-- The block of the copy is given back. The verdict stays in S0. -/
private theorem dropCopy {ok : Bool} {r : Nat → Word} (ses : Session p H lib S base cell)
    (frame : StackFrame S 61440 224 sp)
    (h : CheckMemory H S base start mine [(a, body.length + 1)] k g sp (readLE base cell 8)
      back key u.mem) (small : key.length ≤ 65) (short : body.length < 2 ^ 29)
    (vec : Shortened sp a body u.mem) (site : CallSite sp r (checkRule + 342) u)
    (hold : CheckHold g sp checker version script cell r) (bit : u.regs 10 = if ok then 1 else 0)
    (even : back.toNat % 2 = 0) (next : Judged p H lib post S base start k sp back g mine ok) :
    Served p lib post u := by
  obtain ⟨pc0, r0, m0⟩ := u
  obtain ⟨rfl, top, kept⟩ := site
  dsimp only at *
  obtain ⟨u1, path1, call1, a0, a1⟩ := checkerDrop (ses.code h.work) (frame.room ses) top
    vec.first vec.stop vec.some
  refine .code path1 (destroyBlock ses frame (by decide) call1 (by decide) (call1.mem ▸ h.work)
    (by omega) (call1.mem ▸ h.trail) ⟨_, by simp, callRange_low.trans checkLow_range⟩
    ⟨_, by simp, .refl⟩ a0 a1 fun v site2 keep2 work2 trail2 => ?_)
  rw [call1.mem] at keep2
  have saved2 := (h.held frame small keep2 fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inr ⟨_, by simp, .refl⟩
    · exact .inl callRange_low).1
  obtain ⟨pc2, r2, m2⟩ := v
  obtain ⟨rfl, top2, kept2⟩ := site2
  dsimp only at *
  obtain ⟨u3, path3, pc3, mem3, regs3⟩ := checkerBack (r := r2) (ses.code work2)
  have outer (j : Nat) (mem : j ∈ [3, 4, 20, 24, 25, 26, 27]) : u3.regs j = r j := by
    have own : j ∈ CoreSha.saved := by
      simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; omega
    refine (regs3 j (List.mem_cons_of_mem _ own)).trans ((kept2 j own).trans ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact kept j own
  refine .code path3 (checkerDone (news := [(a, body.length + 1)]) ses frame (mem3 ▸ work2)
    (mem3 ▸ trail2) (mem3 ▸ saved2) even pc3 ((regs3 2 (by simp)).trans top2)
    ((outer 20 (by simp)).trans (hold 20 (by simp))) (fun j mem => ?_) ?_ next)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (outer _ (by simp)).trans (hold _ (by simp))
  · exact (regs3 8 (by simp [CoreSha.saved])).trans
      ((kept2 8 (by simp [CoreSha.saved])).trans bit)

/-- From the copied signature to the return. -/
theorem judge (ses : Session p H lib S base cell) (held : SecpHeld p H S base)
    (cover : lib.Covers (secpLibrary p encode sig)) (faithful : Faithful encode sig)
    (frame : StackFrame S 61440 224 sp)
    (h : CheckMemory H S base start mine [(a, body.length + 1)] (k + need) g sp
      (readLE base cell 8) back key u.mem) (shape : Spend.HasKeyShape key)
    (short : body.length < 2 ^ 29)
    (object : CheckerObject p H S base checker table tx index cache)
    (pc : u.pc = checkRule + 260) (hold : CheckHold g sp checker version script cell u.regs)
    (full : Filled sp a body last u) (even : back.toNat % 2 = 0)
    (code_ : ∀ m, H.Keeps [checkRange sp] start m → HeapScript m script data cap code)
    (hash : DigestCall p H lib post S base k need sp script tx index (checker + 24#64) version
      cache mine data cap code last digest)
    (next : Judged p H lib post S base start k sp back g mine
      (Ecdsa.verifyEncoded false key body digest)) : Served p lib post u := by
  have small : key.length ≤ 65 := keyShort shape
  have own : (a, body.length + 1) ∈ [(a, body.length + 1)] ++ mine := by simp
  have blockAway := h.work.away _ own
  have stackPart : Part (checkRange sp) S := frame.inside
  have usable : Span p.readable a (body.length + 1) :=
    have use := ses.usable h.work (r := (a, body.length + 1)) ⟨_, List.mem_cons_of_mem _ own, .refl⟩
    ⟨use.1, fun i lt => (use.2 i lt).1⟩
  have stop1 : a + word (body.length + 1) + 18446744073709551615#64 = a + word body.length := by
    rw [BitVec.add_assoc]
    exact congrArg (a + ·) (less_word (k := 1) (by omega))
  have lastPart : Part (a + word body.length, 1) (a, body.length + 1) :=
    Part.at_ (s := (a, body.length + 1)) (word body.length) 1 (by
      rw [X86.Counts.value (by omega)])
  have lastByte : readLE u.mem (a + word body.length) 1 = last.toBitVec.zeroExtend 64 := by
    rw [Btcd.RiscV.readByte, slice_byte full.bytes (by simp)]
    simp
  have differ : a ≠ a + word (body.length + 1) := fun eq => by
    have := X86.Counts.differ a (n := body.length + 1) (by omega) (by omega)
    rw [← eq] at this
    simp at this
  have field {m : Memory} {j : Nat} {rest : List (Word × Nat)}
      (work : HeapWork H S base m rest j) (o n : Nat) (fit : o + n ≤ 40) :=
    object.field work o n fit
  obtain ⟨h1, vec1⟩ := shorten frame h small short full
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨u1, path1, call1, a0, a1, a2, a3, a4, a5, a6, a7⟩ := checkerType (ses.code h.work)
    (frame.room ses) (hold 2 (by simp)) full.start full.end_ differ
    (by rw [stop1]; exact usable.field body.length 1 (by omega))
    (by rw [stop1]; exact ((blockAway.mono lastPart).mono_right stackPart).symm.reads)
    (hold 8 (by simp)) object.read object.even (object.away.mono stackPart).reads
    ((field h.work 24 8 (by decide)).symm ▸ object.amount) (hold 18 (by simp))
  refine .code path1 (hash u1 _ (a, body.length + 1) _ call1 a0 (a1.trans (hold 19 (by simp)))
    (a2.trans ((field h.work 8 8 (by decide)).trans object.tx)) (a3.trans ?_)
    (a4.trans (by rw [stop1]; exact lastByte)) a5 a6
    (a7.trans ((field h.work 32 8 (by decide)).trans object.cache)) (call1.mem ▸ h1.work)
    (call1.mem ▸ code_ _ h1.trail.keeps) fun u2 site2 digest2 keep2 work2 => ?_)
  · exact congrArg indexArgument ((field h.work 20 4 (by decide)).trans object.index)
  rw [call1.mem] at keep2
  have below : ∀ r ∈ [(sp - 61440#64, 61440), (sp + 32#64, 32)], Part r (checkLow sp) := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .head (by decide)
    · exact checkLow_slot _ _ (by decide)
  have fromStack (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
      (two : (o + 61440#64).toNat + n ≤ 2 ^ 64) : Apart (sp - 61440#64, 61440) (sp + o, n) := by
    have := Apart.behind (a := sp - 61440#64) (n := n) (k := 61440) (o + 61440#64) one two
    rw [show sp - 61440#64 + (o + 61440#64) = sp + o by
      rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
    exact this.symm
  have h2 := h1.step (more := [(a, body.length + 1)]) frame small keep2 work2
    (h1.trail.next keep2 fun r mem => ⟨_, by simp, (below r mem).trans checkLow_range⟩)
    fun r mem => .inl (below r mem)
  have vec2 := vec1.keeps frame h1.work (by omega) keep2 (fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fromStack _ _ (by decide) (by decide)
    · exact SlotsApart.spots (r := (32#64, 32)) (s := (8#64, 24)) (by decide)) fun r mem =>
      ((blockAway.mono_right stackPart).mono_right ((below r mem).trans checkLow_range)).symm
  have table2 : readLE u2.mem checker 8 = table := by
    have := field h2.work 0 8 (by decide)
    rw [show checker + BitVec.ofNat 64 0 = checker from BitVec.add_zero checker] at this
    exact this.trans object.method
  have entry2 := (h2.work.read object.entryOwn object.entryAway.reads).trans object.entry
  obtain ⟨pc2, r2, m2⟩ := u2
  obtain ⟨rfl, top2, kept2⟩ := site2
  dsimp only at *
  have hold2 : CheckHold g sp checker version script cell r2 := fun j mem => by
    refine Eq.trans ?_ (hold j mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | mem
    · exact top2.trans (hold 2 (by simp)).symm
    · refine (kept2 j (by
        simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false]; omega)).trans ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨u3, path3, call3, b0, b1, b2⟩ := checkerVerify (r := r2) (ses.code h2.work) top2
    (hold2 8 (by simp)) (kept2 9 (by simp [CoreSha.saved])) (kept2 21 (by simp [CoreSha.saved]))
    (hold2 22 (by simp)) table2 (first_access object.read object.even 8 (by decide) (by decide))
    entry2 object.entryRead
  have inner : StackFrame S 50176 192 (sp - 192#64) :=
    frame.callee (BitVec.sub_add_cancel sp 192#64).symm (by decide) (by decide) (by decide)
  have part : Part (verifyRange (sp - 192#64)) (sp - 61440#64, 61440) := by
    have := Part.at_ (s := (sp - 61440#64, 61440)) 11072#64 (50176 + 192)
      (by dsimp only; decide)
    rwa [show (sp - 61440#64, 61440).1 + 11072#64 = sp - 192#64 - BitVec.ofNat 64 50176 by
      change sp - 61440#64 + 11072#64 = sp - 192#64 - 50176#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
  have job : VerifyJob p H lib S base m2 cell (sp - 192#64) (checkRule + 342) (sp + 64#64)
      (sp + 32#64) (sp + 8#64) a encode sig key digest body :=
    { ses, held, cover, faithful, shape
      frame := inner
      even := by decide
      keyStack := (Part.head small).trans (frame.slot 64#64 65 (by decide))
      keyAway := ((fromStack 64#64 65 (by decide) (by decide)).mono part).mono_right (.head small)
      keyBytes := h2.key
      digStack := frame.slot _ _ (by decide)
      digAway := (fromStack _ _ (by decide) (by decide)).mono part
      dig := digest2
      vecStack := frame.slot _ _ (by decide)
      vecEven := (frame.room ses).even 8#64 8 (by decide)
      vecAway := (fromStack _ _ (by decide) (by decide)).mono part
      first := vec2.first
      last := by rw [BitVec.add_assoc]; exact vec2.last
      bound := by omega
      read := span_head usable (Nat.le_succ _)
      away := (work2.away _ (by simp)).symm.mono_right (.head (Nat.le_succ _))
      bytes := vec2.body }
  refine .code path3 (job.served (g := r2) h2.work ⟨call3.pc, call3.mem, call3.link, ?_, call3.kept⟩
    b0 b1 b2 fun v site4 bit4 change => ?_)
  · rw [BitVec.sub_add_cancel]
    exact call3.top
  rw [BitVec.sub_add_cancel] at site4
  have low4 : ∀ r ∈ [verifyRange (sp - 192#64)], Part r (checkLow sp) := fun r mem => by
    rw [List.mem_singleton.mp mem]
    exact part.trans (.head (by decide))
  have h4 := h2.touch frame small change fun r mem => .inl (low4 r mem)
  have vec4 := vec2.keeps frame h2.work (by omega) (.changes change fun r mem => h2.work.owned
    ⟨S, by simp, ((low4 r mem).trans checkLow_range).trans frame.inside⟩) (fun r mem => by
      rw [List.mem_singleton.mp mem]
      exact (fromStack _ _ (by decide) (by decide)).mono part) fun r mem =>
      ((blockAway.mono_right stackPart).mono_right ((low4 r mem).trans checkLow_range)).symm
  exact dropCopy ses frame h4 small short vec4 site4 hold2 bit4 even next

end BtcLean.Impl.ISA.RV64.CoreSpend
