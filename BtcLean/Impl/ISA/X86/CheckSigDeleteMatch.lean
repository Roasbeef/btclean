import BtcLean.Impl.ISA.X86.CheckSigDeleteStart

/-!
  # Comparing the pattern with the script on x86-64

  At each opcode boundary FindAndDelete compares the pattern with the
  next bytes of the script. The pattern may be inline or in a heap block.

  Checked claims:
  * The comparison starts only if enough bytes remain.
  * It stops at the first different byte.
  * A full match moves the iterator behind it and is counted.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs pattern last cur pdata : Word} {pcap size rem found : Nat}

/-- The registers at the start of one comparison. -/
structure DeleteSeek (r : Nat → Word) (sp pattern last cur pdata : Word)
    (pcap size rem found : Nat) : Prop where
  /-- RSP. -/
  top : r 4 = sp
  /-- The registers of the whole scan. -/
  live : DeleteLive r pattern last found
  /-- RBX: the iterator. -/
  cur : r 3 = cur
  /-- RBP: the remaining length. -/
  rest : r 5 = word rem
  /-- R12: the same after sign extension. -/
  wide : r 12 = word rem
  /-- The length of the pattern and, for an inline pattern, its end. -/
  form : (pcap = 0 ∧ pdata = pattern ∧ size ≤ 28 ∧ r 6 = word size ∧ r 7 = word size ∧
      r 10 = pdata + word size) ∨
    (pcap ≠ 0 ∧ r 6 = word (size + 29) ∧ r 8 = word size ∧ r 9 = word size)

/-- The two forms of the pattern have separate comparison heads. -/
def seekHead (pcap : Nat) : Word := if pcap = 0 then delete + 562 else delete + 312

/-- The iterator and the length of the pattern are loaded. -/
theorem seekEnter {pat : List UInt8} (linked : Linked p m) (room : StackRoom p 4112 192 0 sp)
    (top : r 4 = sp) (live : DeleteLive r pattern last found)
    (iter : readLE m (sp + 72#64) 8 = cur) (stop : last = cur + word rem)
    (small : rem < 2 ^ 31) (access : UserSpan p.readable pattern 32)
    (target : HeapScript m pattern pdata pcap pat) :
    CheckedArrives p ⟨delete + 265, r, f, m, fs⟩ (fun t => t.pc = seekHead pcap ∧
      t.fsBase = fs ∧ DeleteSeek t.regs sp pattern last cur pdata pcap pat.length rem found ∧
      t.mem = m) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a28 : UserSpan p.readable (pattern + 28#64) 4 := access.field 28 4 (by decide)
  have short := target.short
  obtain ⟨r13, r14, r15⟩ := live
  subst stop
  have lowr := Counts.low (n := rem) (by omega)
  have signed := Counts.signed small
  have signedp := Counts.signed short
  have low := Counts.low (n := pat.length) (by omega)
  rcases target.form with ⟨short, rfl, rfl, field⟩ | ⟨some, block⟩
  · have value := Counts.value (n := pat.length) (by omega)
    have direct := Counts.inline (n := pat.length) (by omega)
    x86_steps 1 linked ex room [top, r14, r15, iter, field, low, lowr, value, direct, short,
      signed, Counts.distance, Counts.low28, decide_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, rfl⟩
    refine ⟨?_, ⟨?_, ?_, ?_⟩, rfl, ?_, ?_, .inl ⟨rfl, rfl, short, ?_, ?_, ?_⟩⟩ <;>
      simp [put_apply, r13, r14, r15, top]
  · have field := block.size
    have low29 := Counts.low (n := pat.length + 29) (by omega)
    have value := Counts.value (n := pat.length + 29) (by omega)
    have direct := Counts.inline (n := pat.length + 29) (by omega)
    have head : seekHead pcap = coreAMD64FindAndDeleteBase + 312#64 := ite_eq_right (by omega)
    x86_steps 1 linked ex room [top, r14, r15, iter, field, low, lowr, low29, value, direct,
      signed, signedp, Counts.unbias, Counts.biased, Counts.distance, Counts.low28,
      Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top] 312
    refine ⟨by dsimp only; decide, _, .refl, head.symm, rfl, ?_, rfl⟩
    refine ⟨?_, ⟨?_, ?_, ?_⟩, rfl, ?_, ?_, .inr ⟨by omega, ?_, ?_, ?_⟩⟩ <;>
      simp [put_apply, r13, r14, r15, top]

/-- Too few bytes remain, or the comparison starts at the first byte. -/
theorem seekFirst (linked : Linked p m) (room : StackRoom p 4112 192 0 sp)
    (seek : DeleteSeek r sp pattern last cur pdata pcap size rem found)
    (some : 0 < size) (small : rem < 2 ^ 31) (short : size < 2 ^ 31)
    (access : UserSpan p.readable pattern 32) (ptr : pcap ≠ 0 → readLE m pattern 8 = pdata) :
    CheckedArrives p ⟨seekHead pcap, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧
      DeleteSeek t.regs sp pattern last cur pdata pcap size rem found ∧
      (rem < size ∧ t.pc = delete + 377 ∧ t.mem = m ∨
        size ≤ rem ∧ t.pc = delete + 369 ∧ t.regs 0 = pdata ∧ t.regs 2 = pdata + word size ∧
          t.regs 11 = cur ∧ t.mem = storeLE 8 m sp (word size))) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a0 : UserSpan p.readable pattern 8 := by simpa using access.field 0 8 (by decide)
  obtain ⟨top, ⟨r13, r14, r15⟩, r3, r5, r12, form⟩ := seek
  have value := Counts.value (n := rem) (by omega)
  have value2 := Counts.value (n := size) (by omega)
  have differ : (pdata == pdata + word size) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun eq => (beq_eq_false_iff_ne.mp (Counts.differ pdata some (by omega))) eq.symm
  rcases form with ⟨rfl, rfl, le, r6, r7, r10⟩ | ⟨some, r6, r8, r9⟩
  · simp only [seekHead, ↓reduceIte]
    x86_steps 1 linked ex room [top, r12, r7, value, value2]
    by_cases few : rem < size
    · simp only [few, decide_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, ⟨top, ⟨r13, r14, r15⟩, r3, r5, r12,
        .inl ⟨rfl, rfl, le, r6, r7, r10⟩⟩, .inl ⟨trivial, rfl, rfl⟩⟩
    · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
      x86_steps 4 linked ex room [top, r7, r10, r14, differ, r3, Bool.false_eq_true,
        ↓reduceIte] 369
      refine ⟨by dsimp only; decide, _, .refl, rfl, ?_, .inr ⟨by omega, rfl, ?_, ?_, ?_, rfl⟩⟩
      · refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inl ⟨rfl, rfl, le, ?_, ?_, ?_⟩⟩ <;>
          simp [put_apply, *]
      all_goals simp [put_apply]
  · simp only [seekHead, some, ↓reduceIte]
    x86_steps 1 linked ex room [top, r12, r8, value, value2]
    by_cases few : rem < size
    · simp only [few, decide_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl,
        ⟨top, ⟨r13, r14, r15⟩, r3, r5, r12, .inr ⟨some, r6, r8, r9⟩⟩, .inl ⟨trivial, rfl, rfl⟩⟩
    · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
      x86_steps 3 linked ex room [top, r8, r9, r14, ptr some, differ, r3, Bool.false_eq_true,
        ↓reduceIte] 369
      refine ⟨by dsimp only; decide, _, .refl, rfl, ?_, .inr ⟨by omega, rfl, ?_, ?_, ?_, rfl⟩⟩
      · refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inr ⟨some, ?_, ?_, ?_⟩⟩ <;>
          simp [put_apply, *]
      all_goals simp [put_apply]

/-- The iterator moves behind a full match. -/
theorem seekAdvance {rest : Nat} (linked : Linked p m) (room : StackRoom p 4112 192 0 sp)
    (seek : DeleteSeek r sp pattern last cur pdata pcap size rem found)
    (length : readLE m sp 8 = word size) (split : rem = size + rest)
    (stop : last = cur + word rem) (small : rem < 2 ^ 31) (few : found + 1 < 2 ^ 32) :
    CheckedArrives p ⟨delete + 528, r, f, m, fs⟩ (fun t => t.pc = seekHead pcap ∧
      t.fsBase = fs ∧
      DeleteSeek t.regs sp pattern last (cur + word size) pdata pcap size rest (found + 1) ∧
      t.mem = storeLE 8 m (sp + 72#64) (cur + word size)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, ⟨r13, r14, r15⟩, r3, r5, r12, form⟩ := seek
  have signed := Counts.signed (n := rest) (by omega)
  have next : word found + 1#64 = word (found + 1) := Counts.add found 1
  have low := Counts.low few
  have dist : last + -(cur + word size) = word rest := by
    rw [stop, split, ← Counts.add, ← BitVec.add_assoc, BitVec.add_comm (cur + word size),
      ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  rcases form with ⟨rfl, rfl, le, r6, r7, r10⟩ | ⟨some, r6, r8, r9⟩
  · have low28 := Counts.low (n := size) (by omega)
    have value := Counts.value (n := size) (by omega)
    have direct := Counts.inline (n := size) (by omega)
    x86_steps 2 linked ex room [top, length, r3, r13, r15, r6, next, low, dist, signed, low28,
      value, direct, le, Counts.low28, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, rfl⟩
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inl ⟨rfl, rfl, le, ?_, ?_, ?_⟩⟩ <;>
      simp [put_apply, *]
  · have low29 := Counts.low (n := size + 29) (by omega)
    have value := Counts.value (n := size + 29) (by omega)
    have direct := Counts.inline (n := size + 29) (by omega)
    x86_steps 2 linked ex room [top, length, r3, r13, r15, r6, next, low, dist, signed, low29,
      value, direct, Counts.biased, Counts.low28, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, (ite_eq_right some).symm, rfl, ?_, rfl⟩
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inr ⟨some, ?_, ?_, ?_⟩⟩ <;>
      simp [put_apply, *]

/-- The flags of a byte comparison. -/
private theorem sameByte (a b : Word) :
    (readLE m a 1 <<< 56 == readLE m b 1 <<< 56) = decide (m a = m b) := by
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte]
  generalize m a = x
  generalize m b = y
  bv_decide

/-- One pair of bytes is compared. -/
private theorem matchStep {i : Nat} (linked : Linked p m)
    (seek : DeleteSeek r sp pattern last cur pdata pcap size rem found) (lt : i < size)
    (small : size < 2 ^ 31) (one : r 0 = pdata + word i) (two : r 2 = pdata + word size)
    (three : r 11 = cur + word i) (readp : UserSpan p.readable pdata size)
    (readc : UserSpan p.readable cur size) :
    CheckedArrives p ⟨delete + 369, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧ t.mem = m ∧
      DeleteSeek t.regs sp pattern last cur pdata pcap size rem found ∧
      (m (pdata + word i) ≠ m (cur + word i) ∧ t.pc = delete + 377 ∨
        m (pdata + word i) = m (cur + word i) ∧
          t.pc = (if i + 1 = size then delete + 528 else delete + 369) ∧
          t.regs 0 = pdata + word (i + 1) ∧ t.regs 2 = pdata + word size ∧
          t.regs 11 = cur + word (i + 1))) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, ⟨r13, r14, r15⟩, r3, r5, r12, form⟩ := seek
  x86_block linked
  simp only [one, three, BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  refine ⟨readc.field i 1 (by omega), readp.field i 1 (by omega), ?_⟩
  rw [sameByte]
  by_cases same : m (pdata + word i) = m (cur + word i)
  · have next : word i + 1#64 = word (i + 1) := Counts.add i 1
    have last : (pdata + word size == pdata + word (i + 1)) = decide (i + 1 = size) := by
      by_cases eq : i + 1 = size
      · simp [eq]
      · have ne : (word size == word (i + 1)) = false := by
          rw [Counts.same (by omega) (by omega)]
          simpa using Ne.symm eq
        simpa [eq] using ne
    simp only [same, decide_true, ↓reduceIte, BitVec.reduceAdd, BitVec.reduceOfInt]
    x86_steps 1 linked ex linked [top, one, two, three, next, last] 528 369
    have user : (if i + 1 = size then delete + 528 else delete + 369).toNat < 2 ^ 47 := by
      split <;> decide
    have pc : (if decide (i + 1 = size) = true then coreAMD64FindAndDeleteBase + 528#64
        else coreAMD64FindAndDeleteBase + 369#64) =
        if i + 1 = size then delete + 528 else delete + 369 := by simp
    refine ⟨by dsimp only; rw [pc]; exact user, _, .refl, rfl, rfl, ?_,
      .inr ⟨pc, ?_, ?_, ?_⟩⟩
    · refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, form.imp ?_ ?_⟩ <;> simp +contextual [put_apply, *]
    all_goals simp [put_apply, two]
  · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, .inl ⟨same, rfl⟩⟩
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, form.imp ?_ ?_⟩ <;> simp +contextual [put_apply, *]

/-- The whole comparison of one candidate. -/
theorem matchBytes (linked : Linked p m)
    (seek : DeleteSeek r sp pattern last cur pdata pcap size rem found) (some : 0 < size)
    (small : size < 2 ^ 31) (one : r 0 = pdata) (two : r 2 = pdata + word size)
    (three : r 11 = cur) (readp : UserSpan p.readable pdata size)
    (readc : UserSpan p.readable cur size) :
    CheckedArrives p ⟨delete + 369, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧ t.mem = m ∧
      DeleteSeek t.regs sp pattern last cur pdata pcap size rem found ∧
      ((∀ i < size, m (pdata + word i) = m (cur + word i)) ∧ t.pc = delete + 528 ∨
        ¬(∀ i < size, m (pdata + word i) = m (cur + word i)) ∧ t.pc = delete + 377)) := by
  suffices ∀ d i, i + d = size → 0 < d → ∀ r f,
      DeleteSeek r sp pattern last cur pdata pcap size rem found → r 0 = pdata + word i →
      r 2 = pdata + word size → r 11 = cur + word i →
      (∀ j < i, m (pdata + word j) = m (cur + word j)) →
      CheckedArrives p ⟨delete + 369, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧ t.mem = m ∧
        DeleteSeek t.regs sp pattern last cur pdata pcap size rem found ∧
        ((∀ i < size, m (pdata + word i) = m (cur + word i)) ∧ t.pc = delete + 528 ∨
          ¬(∀ i < size, m (pdata + word i) = m (cur + word i)) ∧ t.pc = delete + 377)) from
    this size 0 (by omega) some r f seek (by simp [one, word]) two (by simp [three, word])
      (by simp)
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro i total _ r f seek one two three before
    obtain ⟨user, t, path, tls, mem, seek, ⟨bad, pc⟩ | ⟨good, pc, one, two, three⟩⟩ :=
      matchStep (f := f) (fs := fs) linked seek (by omega) small one two three readp readc
    · exact ⟨user, t, path, tls, mem, seek, .inr ⟨fun all => bad (all i (by omega)), pc⟩⟩
    have before (j) (lt : j < i + 1) : m (pdata + word j) = m (cur + word j) := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact before j lt
      · exact good
    by_cases done : i + 1 = size
    · rw [ite_eq_left done] at pc
      exact ⟨user, t, path, tls, mem, seek, .inl ⟨done ▸ before, pc⟩⟩
    · rw [ite_eq_right done] at pc
      obtain ⟨pc2, r2, f2, m2, fs2⟩ := t
      dsimp only at *
      subst pc tls mem
      obtain ⟨user, t, path2, post⟩ := ih (i + 1) (by omega) (by omega) r2 f2 seek one two three
        before
      exact ⟨user, t, path.trans path2, post⟩

end BtcLean.Impl.ISA.X86.CheckSig
