import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.CheckSigChecker

/-!
  # The shorter signature of the x86-64 ECDSA checker

  The checker requests a block, copies the signature and moves the end of
  the vector back by one byte.

  Checked claims:
  * An empty signature gives the answer zero without a request.
  * Otherwise the vector holds the signature without its last byte, and
    the last byte is passed on as the hash type.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs sp back guard vecSig ptr checker version script a : Word}
  {mine : List (Word × Nat)} {k n : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {key sig body : List UInt8} {last : UInt8}

/-- The vector after the copy: the start, the end and the end of the
block. The block has one more byte than the contents. -/
structure Shortened (sp a : Word) (body : List UInt8) (m : Memory) : Prop where
  /-- The start. -/
  first : readLE m (sp + 16#64) 8 = a
  /-- The end. -/
  last : readLE m (sp + 24#64) 8 = a + word body.length
  /-- The end of the block. -/
  stop : readLE m (sp + 32#64) 8 = a + word (body.length + 1)
  /-- The contents. -/
  body : ShaReply.argument m a (word body.length) = body

/-- The amount field of the checker object. -/
structure AmountField (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (checker : Word) : Prop where
  /-- It can be read. -/
  read : UserSpan p.readable (checker + 24#64) 8
  /-- It is in use. -/
  own : H.Owned base (checker + 24#64) 8
  /-- It is not on the stack. -/
  away : Apart S (checker + 24#64, 8)
  /-- It is not negative. -/
  small : (readLE base (checker + 24#64) 8).toNat < 2 ^ 63

/-- The last byte leaves the vector. -/
private theorem takeType (ses : Session p H lib S base fs) (frame : StackFrame S 61440 224 sp)
    (h : CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key u.mem)
    (small : key.length ≤ 65) (short : body.length < 520)
    (field : AmountField p H S base checker) (pc : u.pc = checkRule + 299) (tls : u.fsBase = fs)
    (df : u.directionFlag = false) (top : u.regs 4 = sp)
    (stop : u.regs 12 = a + word (body.length + 1)) (block : u.regs 7 = a)
    (kept : ∀ j ∈ calleeSaved, j ≠ 12 → u.regs j = checking sp checker version script vecSig j)
    (first : readLE u.mem (sp + 16#64) 8 = a)
    (stop2 : readLE u.mem (sp + 32#64) 8 = a + word (body.length + 1))
    (bytes : ShaReply.argument u.mem a (word (body.length + 1)) = body ++ [last])
    (next : ∀ v slot, CallSite sp fs (checking sp checker version script slot) (checkRule + 349) v →
      v.regs 8 = last.toBitVec.zeroExtend 64 →
      CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key v.mem →
      Shortened sp a body v.mem → Served p lib post v) : Served p lib post u := by
  have room := frame.room ses (by decide)
  have mem : (a, body.length + 1) ∈ [(a, body.length + 1)] ++ mine := by simp
  have stackPart : Part (checkRange sp) S := frame.inside
  have away : Apart (a, body.length + 1) (checkRange sp) := (h.work.away _ mem).mono_right stackPart
  have usable := ses.readable h.work (r := (a, body.length + 1))
    ⟨_, List.mem_cons_of_mem _ mem, .refl⟩ (by dsimp only; omega)
  have back1 : a + word (body.length + 1) - 1 = a + word body.length := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have lastByte : u.mem (a + word body.length) = last.toBitVec := by
    rw [slice_byte bytes (by simp)]
    simp
  have differ : a ≠ a + word (body.length + 1) := by
    intro eq
    have zero : word (body.length + 1) = 0 := by
      simpa using eq.symm
    have := congrArg BitVec.toNat zero
    rw [Counts.value (by omega)] at this
    simp at this
  have amount := h.work.read field.own field.away.reads
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, v, path, pc1, tls1, mem1, eight, slot1, kept1⟩ := copyType (f := f0) (ses.code h.work)
    room (kept 5 (by simp [calleeSaved]) (by decide)) stop block differ
    (by rw [back1]; exact usable.field _ 1 (by omega))
    (by rw [back1]; exact ((away.mono (Part.at_ (s := (a, _)) (word body.length) 1 (by
        rw [Counts.value (by omega)]))).symm).reads)
    (kept 3 (by simp [calleeSaved]) (by decide)) field.read
    (field.away.mono stackPart).reads (by
        change (readLE m0 (checker + 24#64) 8).toNat < 2 ^ 63
        rw [amount]; exact field.small)
  have keep : Changes ([] ++ spots sp [(24, 8)]) m0 v.mem := by
    rw [mem1]
    exact (StackBlock.spotStore (r := (24, 8)) (by simp) (by decide) _ _).trans
      (StackBlock.spotStore (r := (24, 8)) (by simp) (by decide) _ _)
  have h1 := h.keeps frame small keep (by simp)
    (List.forall_mem_singleton.mpr (by decide))
  rw [back1] at mem1 eight slot1
  refine .code path (next v (a + word body.length) ⟨pc1, (kept1 4 (by simp) (by decide)).trans top,
    fun j own => ?_, tls1, path.direction.trans df⟩ (by rw [eight, lastByte]) h1 ⟨?_, ?_, ?_, ?_⟩)
  · by_cases eq : j = 12
    · subst eq; exact slot1
    · rw [kept1 j (List.mem_cons_of_mem _ own) eq, kept j own eq]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at own
      rcases own with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl eq
  · exact (keep.read (StackBlock.clearSpot sp 16 8 (by decide))).trans first
  · rw [mem1, StackReads.eight]
  · exact (keep.read (StackBlock.clearSpot sp 32 8 (by decide))).trans stop2
  · have old : ShaReply.argument m0 a (word body.length) = body := by
      have := slice_append m0 a (n := body.length) (k := 1) (by omega)
      rw [bytes, slice_one] at this
      exact (List.append_inj_left' this rfl).symm
    refine (keep.argument ?_).trans old
    rw [Counts.value (by omega)]
    refine Clear.apart (r := (a, body.length)) fun q own => ?_
    obtain rfl : q = (sp + 24, 8) := List.mem_singleton.mp own
    exact ((away.mono (Part.head (by omega))).mono_right (checkRange_slot 24 8 (by decide))).symm

/-- A call that keeps to its stack preserves the record. -/
theorem CheckMemory.called {more : List (Word × Nat)} {j : Nat}
    (h : CheckMemory H S base start mine news k g sp guard back key m)
    (frame : StackFrame S 61440 224 sp) (small : key.length ≤ 65)
    (keep : H.Keeps [callRange sp] m heap) (work : HeapWork H S base heap (more ++ mine) j)
    (trail : HeapTrail H [checkRange sp] start heap more) :
    CheckMemory H S base start mine more j g sp guard back key heap := by
  obtain ⟨saved, copy⟩ := h.held frame small keep
    (StackBlock.clearSpot (os := [(18446744073709547512#64, 4096)]) sp 80#64 65 (by decide))
    (StackBlock.clearSpot (os := [(18446744073709547512#64, 4096)]) sp 152#64 72 (by decide))
  exact ⟨work, trail, saved, copy⟩

/-- The stack below the checker lies in its range. -/
theorem callRange_part : Part (callRange sp) (checkRange sp) :=
  checkRange_slot 18446744073709547512#64 4096 (by decide)

/-- The signature is copied and its last byte is removed. -/
theorem copySig (ses : Session p H lib S base fs) (frame : StackFrame S 61440 224 sp)
    (h : CheckMemory H S base start mine [] (k + 1) g sp guard back key u.mem)
    (small : key.length ≤ 65) (vec : Operand p H S base vecSig ptr sig) (short : sig.length ≤ 520)
    (field : AmountField p H S base checker)
    (site : CallSite sp fs (checking sp checker version script vecSig) (checkRule + 167) u)
    (none : sig = [] → ∀ v, v.pc = checkRule + 461 → v.fsBase = fs → v.regs 5 = sp + 208#64 →
      v.regs 0 = 0 → v.directionFlag = false →
      CheckMemory H S base start mine [] (k + 1) g sp guard back key v.mem → Served p lib post v)
    (next : ∀ body last a, sig = body ++ [last] → ∀ v slot,
      CallSite sp fs (checking sp checker version script slot) (checkRule + 349) v →
      v.regs 8 = last.toBitVec.zeroExtend 64 →
      CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key v.mem →
      Shortened sp a body v.mem → Served p lib post v) : Served p lib post u := by
  have room := frame.room ses (by decide)
  have vecGap : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 vecSig 16 :=
    (vec.away.mono frame.inside).reads
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have bp : r0 5 = sp + 208#64 := kept 5 (by simp [calleeSaved])
  obtain ⟨-, u1, path1, heap1, keep1, res1⟩ := copyRequestSig (f := f0) (ses.code h.work) room top
    bp (kept 12 (by simp [calleeSaved])) vec.read vecGap (vec.begin h.work) (vec.finish h.work)
    short
  have df1 := path1.direction.trans df
  refine .code path1 ?_
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at res1
    obtain ⟨pc1, tls1, bp1, zero, mem1⟩ := res1
    refine none empty u1 pc1 tls1 bp1 zero df1 ?_
    rw [mem1]
    exact h.keeps (rs := []) (os := [(8, 32)]) frame small keep1 (by simp)
      (List.forall_mem_singleton.mpr (by decide))
  rw [ite_eq_right empty] at res1
  obtain ⟨call1, count1, size1⟩ := res1
  obtain ⟨body, last, rfl⟩ : ∃ body last, sig = body ++ [last] :=
    ⟨sig.dropLast, sig.getLast empty, (List.dropLast_append_getLast empty).symm⟩
  have len : (body ++ [last]).length = body.length + 1 := by simp
  rw [len] at short count1 size1
  have wide : Changes ([] ++ spots sp [(18446744073709551608#64, 48)]) m0 u1.mem :=
    call1.changes (StackBlock.spots_cover keep1 (by simp)) ⟨_, List.mem_cons_self, by decide⟩
  have h1 := h.keeps frame small wide (by simp) (List.forall_mem_singleton.mpr (by decide))
  refine createBlock ses frame (by decide) (by decide) call1 df1 (by decide) h1.work h1.trail
    ⟨_, by simp, callRange_part⟩ count1 (by omega) (by unfold heapLimit; omega)
    fun u2 site2 keep2 work2 trail2 => ?_
  have h2 := h1.called (more := [(u2.regs 0, body.length + 1)]) frame small keep2 work2 trail2
  have size2 : readLE u2.mem (sp + 8#64) 8 = word (body.length + 1) :=
    (keep2.read (h1.work.owned (r := (sp + 8#64, 8)) ⟨S, by simp, frame.slot _ _ (by decide)⟩)
      (StackBlock.clearSpot (os := [(18446744073709547512#64, 4096)]) sp 8#64 8
        (by decide))).trans size1
  obtain ⟨pc2, r2, f2, m2, fs2⟩ := u2
  obtain ⟨rfl, top2, kept2, tls2, df2⟩ := site2
  dsimp only at *
  subst tls2
  have kept2 : ∀ j ∈ calleeSaved, r2 j = checking sp checker version script vecSig j :=
    fun j mem => (kept2 j mem).trans (kept j mem)
  have own2 : (r2 0, body.length + 1) ∈ [(r2 0, body.length + 1)] ++ mine := by simp
  have dst := ses.writable work2 (r := (r2 0, body.length + 1))
    ⟨_, List.mem_cons_of_mem _ own2, .refl⟩ (by dsimp only; omega)
  have srcRead := vec.readData
  rw [len] at srcRead
  have last2 := vec.finish work2
  rw [len] at last2
  obtain ⟨-, u3, path3, heap3, keep3, first3, stop3, res3⟩ := copyPlace (f := f2) 
    (sig := body ++ [last]) (ses.code work2) room top2 (kept2 5 (by simp [calleeSaved]))
    (kept2 12 (by simp [calleeSaved])) vec.read vecGap (vec.begin work2) (vec.finish work2)
    (by rw [len]; exact size2) (by simp) (by rw [len]; exact short) rfl
    (by simpa using dst.field 0 1 (by omega)) (by simpa using srcRead.field 0 1 (by omega))
  have df3 := path3.direction.trans df2
  rw [len] at stop3 res3
  refine .code path3 ?_
  have h3 := h2.keeps (rs := []) (os := [(16, 24)]) frame small keep3 (by simp)
    (List.forall_mem_singleton.mpr (by decide))
  have data3 := vec.contents h3.work
  rw [len] at data3
  by_cases one : body.length + 1 = 1
  · obtain rfl : body = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [ite_eq_left one] at res3
    obtain ⟨pc4, tls4, top4, slot4, block4, kept4, mem4⟩ := res3
    have keep4 : Changes ([(r2 0, 1)] ++ spots sp []) heap3 u3.mem := by
      rw [mem4]
      exact storeLE_changes
    have h4 := h3.keeps frame small keep4 (by simpa using Part.refl) (by simp)
    have clear (o : Word) (fit : (o + 61440#64).toNat + 8 ≤ 61664) :
        Clear ([(r2 0, 1)] ++ spots sp []) (sp + o) 8 :=
      Clear.apart (r := (sp + o, 8)) fun q mem => by
        obtain rfl : q = (r2 0, 1) := by simpa [spots] using mem
        exact (h3.work.away _ (by simp)).mono_right (frame.slot o 8 fit)
    refine takeType ses frame h4 small (by simp) field pc4 tls4 df3 top4 slot4 block4
      (fun j mem no => (kept4 j mem no).trans (kept2 j mem))
      ((keep4.read (clear 16 (by decide))).trans first3)
      ((keep4.read (clear 32 (by decide))).trans stop3) ?_ (next [] last (r2 0) rfl)
    have byte := slice_byte data3 (i := 0) (by simp)
    have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
    rw [zero] at byte
    rw [mem4]
    refine (slice_one _ _).trans ?_
    simp [storeLE, readLE, byte]
  · rw [ite_eq_right one] at res3
    obtain ⟨call4, dst4, src4, count4⟩ := res3
    have keep4 : Changes ([] ++ spots sp [(18446744073709551608#64, 8)]) heap3 u3.mem :=
      call4.changes .refl ⟨_, List.mem_cons_self, by decide⟩
    have h4 := h3.keeps frame small keep4 (by simp) (List.forall_mem_singleton.mpr (by decide))
    refine copyBlock ses frame (by decide) (by decide) call4 df3 (by decide) h4.work (by omega)
      dst4 src4 count4 ⟨_, own2, .refl⟩ srcRead
      (by have := vec.awayData; rwa [len] at this) fun u5 site5 ret5 keep5 bytes5 work5 => ?_
    have h5 := h4.keeps (rs := [(r2 0, body.length + 1)]) (os := [(18446744073709547512#64, 4096)])
      frame small keep5 (by simpa using Part.refl) (List.forall_mem_singleton.mpr (by decide))
    have data4 := vec.contents h4.work
    rw [len] at data4
    obtain ⟨pc5, r5, f5, m5, fs5⟩ := u5
    obtain ⟨rfl, top5, kept5, tls5, df5⟩ := site5
    dsimp only at *
    subst tls5
    obtain ⟨-, u6, path6, pc6, tls6, mem6, block6, kept6⟩ := copyPlaced (f := f5) (r := r5)
      (ses.code h5.work) ret5
    have clear (o : Word) (fit : (o + 61440#64).toNat + 8 ≤ 61664)
        (far : ∀ i : Fin 8, 4096 ≤ (o + BitVec.ofNat 64 i.val - 18446744073709547512#64).toNat) :
        Clear ([(r2 0, body.length + 1)] ++ spots sp [(18446744073709547512#64, 4096)])
          (sp + o) 8 := by
      intro q mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain rfl := List.mem_singleton.mp mem
        exact ((h4.work.away _ own2).mono_right (frame.slot o 8 fit)).reads
      · exact StackBlock.clearSpot sp o 8 (by simpa using far) q mem
    rw [← mem6] at h5
    have keep5 : Changes ([(r2 0, body.length + 1)] ++ spots sp [(18446744073709547512#64, 4096)])
      u3.mem u6.mem := mem6 ▸ keep5
    refine .code path6 (takeType (vecSig := vecSig) ses frame h5 small (by omega) field pc6 tls6
      (path6.direction.trans df5) ((kept6 4 (by simp)).trans top5) ?_ block6 (fun j mem no => ?_)
      ?_ ?_ ?_ (next body last (r2 0) rfl))
    · rw [kept6 12 (by simp [calleeSaved]), kept5 12 (by simp [calleeSaved])]
      rfl
    · rw [kept6 j (List.mem_cons_of_mem _ mem), kept5 j mem, put_apply, ite_eq_right no]
      exact kept2 j mem
    · exact (keep5.read (clear 16 (by decide) (by decide))).trans
        ((keep4.read (StackBlock.clearSpot sp 16 8 (by decide))).trans first3)
    · exact (keep5.read (clear 32 (by decide) (by decide))).trans
        ((keep4.read (StackBlock.clearSpot sp 32 8 (by decide))).trans stop3)
    · rw [mem6]
      exact bytes5.trans data4

end BtcLean.Impl.ISA.X86.CheckSig
