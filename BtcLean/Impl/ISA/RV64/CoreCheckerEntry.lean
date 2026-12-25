import BtcLean.Impl.ISA.RV64.CoreCheckerCopy
import BtcLean.Impl.ISA.RV64.CoreCheckerObject
import BtcLean.Impl.ISA.RV64.CoreChecker
import BtcLean.Impl.ISA.RV64.CoreVerify

/-!
  # The key test and the key copy in the RV64 ECDSA checker

  Checked claims:
  * A key without a known form ends the call with the answer zero.
  * Any other key is copied to the frame of the checker.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell sp back guard script vecSig vecKey ptrKey checker version : Word} {q : Nat → Word} {u :
    State}
  {m0 : Memory} {k : Nat} {post : State → Prop} {key : List UInt8} {mine : List (Word × Nat)}

/-- A key of a known form has a known tag. -/
private theorem keyTag {tag : UInt8} {rest : List UInt8} (shape : Spend.HasKeyShape (tag :: rest)) :
    tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 6 ∨ tag = 7 := by
  rw [Spend.HasKeyShape, Spend.keySize] at shape
  split_ifs at shape with one two
  · tauto
  · tauto

/-- The copy of a key of a known form, up to the test of the signature. -/
private theorem copyKey (ses : Session p H lib S base cell) (frame : StackFrame S 61440 224 sp)
    (keyVec : Operand p H S base vecKey ptrKey key) (work : HeapWork H S base u.mem mine k)
    (trail : HeapTrail H [checkRange sp] m0 u.mem [])
    (saved : Slots u.mem sp (checkSaved q guard back)) (shape : Spend.HasKeyShape key)
    (pc2 : u.pc = HeapService.copy.base) (link2 : u.regs 1 = checkRule + 162)
    (hold2 : CheckHold q sp checker version script cell u.regs) (nine2 : u.regs 9 = vecSig)
    (b0 : u.regs 10 = sp + 64#64) (b1 : u.regs 11 = ptrKey) (b2 : u.regs 12 = word key.length)
    (next : ∀ v, v.pc = checkRule + 192 →
      CheckHold q sp checker version script cell v.regs → v.regs 9 = vecSig →
      CheckMemory H S base m0 mine [] k q sp guard back key v.mem →
      Served p lib post v) : Served p lib post u := by
  have room := frame.room ses
  have small := keyShort shape
  have value : (word key.length).toNat = key.length := X86.Counts.value (by omega)
  have callS : Part (callRange sp) S := frame.scratch (by decide) _ (by simp)
  have keySlot : Part (sp + 64#64, key.length) (checkRange sp) :=
    (Part.head small).trans (checkRange_slot 64#64 65 (by decide))
  refine transfer (g := u.regs) (m := u.mem) (sp := sp) ses frame (by decide)
    ⟨pc2, rfl, link2, hold2 2 (by simp), fun _ _ => rfl⟩ (by decide)
    (.inr ⟨rfl, (keyVec.awayData.mono (keySlot.trans frame.inside))⟩) work
    trail ⟨_, by simp, callRange_low.trans checkLow_range⟩ b0 b1 b2 (by omega)
    keyVec.readData (keyVec.awayData.mono callS) ⟨S, by simp, keySlot.trans frame.inside⟩
    (((checkLow_apart 64#64 65 (by decide) (by decide)).mono callRange_low).mono_right
      (.head small)) ⟨_, by simp, keySlot⟩ fun u3 site3 keep3 bytes3 _ work3 trail3 => ?_
  have copy3 : ShaReply.argument u3.mem (sp + 64#64) (word key.length) = key :=
    (moved_argument (by omega) bytes3).trans (keyVec.contents work)
  have h3 : CheckMemory H S base m0 mine [] k q sp
      guard back key u3.mem :=
    ⟨work3, trail3, saved.changes keep3 (lo := 136) (n := 88) (Clear.apart (r := (sp + 136#64,
      88)) fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact (SlotsApart.spots (r := (64#64, 65)) (s := (136#64, 88)) (by decide)).mono
          (.head small)
      · exact (checkLow_apart 136#64 88 (by decide) (by decide)).mono callRange_low)
        (by simp [checkSaved]), copy3⟩
  obtain ⟨pc3, r3, m3⟩ := u3
  obtain ⟨rfl, top3, kept3⟩ := site3
  dsimp only at *
  have hold3 : CheckHold q sp checker version script cell r3 := fun j mem => by
    refine Eq.trans ?_ (hold2 j mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | mem
    · exact top3.trans (hold2 2 (by simp)).symm
    · exact kept3 j (by
        simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false]; omega)
  obtain ⟨tag, rest, split⟩ : ∃ tag rest, key = tag :: rest := by
    cases key with
    | nil => exact shape.elim
    | cons tag rest => exact ⟨tag, rest, rfl⟩
  have byte3 : readLE m3 (sp + 64#64) 1 = tag.toBitVec.zeroExtend 64 := by
    have := slice_byte (i := 0) copy3 (by rw [split]; simp)
    rw [show sp + 64#64 + BitVec.ofNat 64 0 = sp + 64#64 from BitVec.add_zero _] at this
    rw [Btcd.RiscV.readByte, this]
    simp [split]
  obtain ⟨u4, path4, pc4, mem4, same4⟩ := checkerAgain (ses.code work3) room top3 byte3
    (keyTag (rest := rest) (by rwa [split] at shape))
  have hold4 : CheckHold q sp checker version script cell u4.regs := fun j mem =>
    (same4 j (by
      simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega)).trans (hold3 j mem)
  have nine4 : u4.regs 9 = vecSig :=
    (same4 9 (by simp [CoreSha.saved])).trans ((kept3 9 (by simp [CoreSha.saved])).trans
      nine2)
  exact .code path4 (next u4 pc4 hold4 nine4 (by rw [mem4]; exact h3))

/-- From the entry to the test of the signature. -/
theorem takeKey (ses : Session p H lib S base cell) (frame : StackFrame S 61440 224 sp)
    (even : back.toNat % 2 = 0) (keyVec : Operand p H S base vecKey ptrKey key)
    (call : Calling (sp + 224#64) q m0 checkRule back u) (work : HeapWork H S base m0 mine k)
    (a0 : u.regs 10 = checker) (a1 : u.regs 11 = vecSig) (a2 : u.regs 12 = vecKey)
    (a3 : u.regs 13 = script) (a4 : u.regs 14 = version)
    (none : ¬Spend.HasKeyShape key → Judged p H lib post S base m0 k sp back q mine false)
    (next : Spend.HasKeyShape key → ∀ v, v.pc = checkRule + 192 →
      CheckHold q sp checker version script cell v.regs → v.regs 9 = vecSig →
      CheckMemory H S base m0 mine [] k q sp (readLE base cell 8) back key v.mem →
      Served p lib post v) : Served p lib post u := by
  have room := frame.room ses
  obtain ⟨pc0, r0, heap⟩ := u
  obtain ⟨pc, rfl, link, top, kept⟩ := call
  dsimp only at *
  rw [show (checkRule : Word) = checkRule + 0 from (BitVec.add_zero _).symm] at pc
  subst pc
  have trail0 : HeapTrail H [checkRange sp] heap heap [] := .start
  obtain ⟨u1, path1, pc1, top1, first1, last1, cell1, same1, keep1, saved1⟩ :=
    checkerEnter (key := key) (ses.code work) room top kept link
      (⟨ses.slotRead, ses.slot work, frame.guardSlot ses, ses.tls, ses.canary work,
        frame.guard ses⟩) a2 keyVec.read keyVec.even (keyVec.begin work) (keyVec.finish work)
      (by have := keyVec.small; omega)
  have own1 : ∀ o ∈ [((136, 8) : Word × Nat), (152, 72)],
      (o.1 + BitVec.ofNat 64 61440).toNat + o.2 ≤ 61440 + 224 := by
    simp only [List.forall_mem_cons]
    exact ⟨by decide, by decide, by simp⟩
  have work1 := frame.changes work keep1 own1
  have trail1 := trail0.changes keep1 (frame.owned work own1) fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, by simp, checkRange_slot o.1 o.2 (own1 o own)⟩
  have kept1 : ∀ j ∈ [3, 4, 24, 25, 26, 27], u1.regs j = q j := fun j mem =>
    (same1 j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; omega)).trans
      (kept j (by
        simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; omega))
  refine .code path1 ?_
  obtain ⟨pc0, r1, m1⟩ := u1
  dsimp only at *
  by_cases empty : key = []
  · rw [ite_eq_left empty] at pc1
    subst pc1
    obtain ⟨u2, path2, pc2, mem2, zero2, same2⟩ := checkerZero (r := r1) (ses.code work1)
    exact .code path2 (checkerDone ses frame (mem2 ▸ work1) (mem2 ▸ trail1) (mem2 ▸ saved1)
      even pc2 ((same2 2 (by decide)).trans top1) ((same2 20 (by decide)).trans cell1)
      (fun j mem => (same2 j (by rintro rfl; simp at mem)).trans (kept1 j mem))
      (zero2.trans rfl)
      (none (by simp [Spend.HasKeyShape, empty])))
  rw [ite_eq_right empty] at pc1
  subst pc1
  obtain ⟨u2, path2, mem2, res2⟩ := checkerKey (ses.code work1) empty top1 first1 last1 cell1
    keyVec.small keyVec.readData (keyVec.contents work1) kept1
  refine .code path2 ?_
  rcases res2 with ⟨bad, pc2, zero2, top2, cell2, kept2⟩ |
    ⟨shape, pc2, link2, hold2, nine2, b0, b1, b2⟩
  · exact checkerDone ses frame (mem2 ▸ work1) (mem2 ▸ trail1) (mem2 ▸ saved1) even pc2
      top2 cell2 kept2 (zero2.trans rfl) (none bad)
  have hold2 : CheckHold q sp checker version script cell u2.regs := by
    rwa [same1 10 (by simp), same1 14 (by simp), same1 13 (by simp), a0, a4, a3] at hold2
  exact copyKey ses frame keyVec (mem2 ▸ work1) (mem2 ▸ trail1) (mem2 ▸ saved1) shape pc2 link2
    hold2 (nine2.trans ((same1 11 (by simp)).trans a1)) b0 b1 b2 (next shape)

end BtcLean.Impl.ISA.RV64.CoreSpend
