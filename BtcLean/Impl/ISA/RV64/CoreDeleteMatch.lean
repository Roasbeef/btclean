import BtcLean.Impl.ISA.RV64.CoreDeleteStart

/-!
  # Comparing the pattern on RV64

  FindAndDelete compares the bytes at its iterator with the pattern. A full
  match moves the iterator behind the match, and the comparison starts
  again.

  Checked claims:
  * The comparison ends at the first different byte.
  * Too few remaining bytes are never a match.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open X86 (Counts.low Counts.value Counts.signed Counts.add Counts.same Counts.distance)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g r : Nat → Word}
  {sp script pattern last cur pdata z : Word} {pcap size rem found : Nat}

/-- The registers at the start of one comparison. -/
structure DeleteSeek (g r : Nat → Word) (sp script pattern last cur pdata z : Word)
    (pcap size rem found : Nat) : Prop where
  /-- The registers of the whole scan. -/
  live : DeleteLive g r sp script pattern last found
  /-- S0: the iterator. -/
  cur : r 8 = cur
  /-- S2: the remaining length. -/
  rest : r 18 = word rem
  /-- S1: the same before the sign extension. -/
  raw : r 9 = word rem
  /-- S6: the size field of the result. -/
  result : r 22 = z
  /-- A6: the size field of the pattern. -/
  field : r 16 = word (sizeField pcap size)
  /-- The length of the pattern and, for an inline pattern, its end. -/
  form : (pcap = 0 ∧ pdata = pattern ∧ size ≤ 28 ∧ r 17 = word size ∧
      r 29 = pattern + word size) ∨
    (pcap ≠ 0 ∧ r 6 = word size ∧ r 28 = word size)

/-- The registers that the comparison leaves alone. -/
def seekKept : List Nat := [2, 3, 4, 6, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29]

/-- The comparison only uses scratch registers. -/
theorem DeleteSeek.same {t : Nat → Word}
    (h : DeleteSeek g r sp script pattern last cur pdata z pcap size rem found)
    (same : ∀ j ∈ seekKept, t j = r j) :
    DeleteSeek g t sp script pattern last cur pdata z pcap size rem found := by
  simp only [seekKept, List.forall_mem_cons] at same
  obtain ⟨r2, r3, r4, r6, r8, r9, r16, r17, r18, r19, r20, r21, r22, r23, r24, r26,
    r28, r29, -⟩ := same
  refine ⟨h.live.same (by simp [*]), r8.trans h.cur, r18.trans h.rest, r9.trans h.raw,
    r22.trans h.result, r16.trans h.field, ?_⟩
  rw [r17, r29, r6, r28]
  exact h.form

/-- The two forms of the pattern have separate comparison heads. -/
def seekHead (pcap : Nat) : Word := if pcap = 0 then delete + 388 else delete + 240

/-- The iterator and the length of the pattern are loaded. -/
theorem seekEnter {pat : List UInt8} (linked : Linked p m) (room : Room p 4096 224 0 sp)
    (live : DeleteLive g r sp script pattern last found) (result : r 22 = z)
    (iter : readLE m (sp + 64#64) 8 = cur) (stop : last = cur + word rem)
    (small : rem < 2 ^ 31) (access : DataAccess p.readable (pattern + 28#64) 4)
    (target : HeapScript m pattern pdata pcap pat) (short : pat.length < 2 ^ 30) :
    CheckedArrives p ⟨delete + 198, r, m⟩ (fun t => t.pc = seekHead pcap ∧
      DeleteSeek g t.regs sp script pattern last cur pdata z pcap pat.length rem found ∧
      t.mem = m) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, r19, r20, r21, r23, r24, r26, gp, tp⟩ := live
  subst stop
  have signed := Counts.signed small
  rcases target.form with ⟨short, rfl, rfl, field⟩ | ⟨some, block⟩
  · have value := Counts.value (n := pat.length) (by omega)
    have sign := Counts.signed (n := pat.length) (by omega)
    rv_steps 1 linked ex room [top, r20, r21, r23, iter, field, value, sign, signed, short,
      shifts (n := pat.length) (by omega), Counts.distance]
    refine ⟨_, .refl, rfl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
      .inl ⟨rfl, rfl, short, ?_, ?_⟩⟩, rfl⟩ <;> simp [put_apply, sizeField, *]
  · have field := block.size
    have value := Counts.value (n := pat.length + 29) (by omega)
    have low := Counts.low (n := pat.length + 29) (by omega)
    have sign := Counts.signed (n := pat.length + 29) (by omega)
    have sign2 := Counts.signed (n := pat.length) (by omega)
    have none : pcap ≠ 0 := by omega
    have less : word (pat.length + 29) + 18446744073709551587#64 = word pat.length := by
      rw [← Counts.add, BitVec.add_assoc]
      exact BitVec.add_zero _
    rv_steps 1 linked ex room [top, r20, r21, r23, iter, field, value, low, sign, sign2, signed,
      less, shifts (n := pat.length + 29) (by omega), shifts (n := pat.length) (by omega),
      Counts.distance, Nat.not_le.mpr (by omega : 28 < pat.length + 29)]
    refine ⟨_, .refl, (ite_eq_right none).symm, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
      ?_, ?_, ?_, .inr ⟨none, ?_, ?_⟩⟩, rfl⟩ <;> simp [put_apply, sizeField, *]

/-- Too few bytes remain, or the comparison starts at the first byte. -/
theorem seekFirst (linked : Linked p m)
    (seek : DeleteSeek g r sp script pattern last cur pdata z pcap size rem found)
    (some : 0 < size) (small : rem < 2 ^ 31) (short : size < 2 ^ 31)
    (access : DataAccess p.readable pattern 8) (ptr : pcap ≠ 0 → readLE m pattern 8 = pdata) :
    CheckedArrives p ⟨seekHead pcap, r, m⟩ (fun t =>
      DeleteSeek g t.regs sp script pattern last cur pdata z pcap size rem found ∧ t.mem = m ∧
      (rem < size ∧ t.pc = delete + 282 ∨
        size ≤ rem ∧ t.pc = delete + 270 ∧ t.regs 10 = word size ∧ t.regs 11 = pdata + word size ∧
          t.regs 15 = pdata ∧ t.regs 14 = cur)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have value := Counts.value (n := rem) (by omega)
  have value2 := Counts.value (n := size) (by omega)
  have differ : (pdata + word size == pdata) = false := by
    have := same_place pdata (i := size) (j := 0) (by omega) (by decide)
    rw [show pdata + word 0 = pdata from BitVec.add_zero _] at this
    simpa [some.ne'] using this
  rcases seek.form with ⟨rfl, rfl, le, r17, r29⟩ | ⟨none, r6, r28⟩
  · simp only [seekHead, ↓reduceIte]
    rv_steps 1 linked ex linked [seek.rest, r17, value, value2]
    by_cases few : rem < size
    · simp only [few, decide_true, ↓reduceIte]
      exact ⟨_, .refl, seek, rfl, .inl ⟨trivial, rfl⟩⟩
    · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
      rv_steps 3 linked ex linked [r17, r29, seek.live.pattern, seek.cur, differ] 270
      exact ⟨_, .refl, seek.same (by simp [seekKept, put_apply]), rfl,
        .inr ⟨by omega, rfl, by simp [put_apply], by simp [put_apply], by simp [put_apply],
          by simp [put_apply]⟩⟩
  · simp only [seekHead, none, ↓reduceIte]
    rv_steps 1 linked ex linked [seek.rest, r6, value, value2]
    by_cases few : rem < size
    · simp only [few, decide_true, ↓reduceIte]
      exact ⟨_, .refl, seek, rfl, .inl ⟨trivial, rfl⟩⟩
    · simp only [few, decide_false, Bool.false_eq_true, ↓reduceIte]
      rv_steps 2 linked ex linked [r6, r28, seek.live.pattern, seek.cur, ptr none, differ] 270
      exact ⟨_, .refl, seek.same (by simp [seekKept, put_apply]), rfl,
        .inr ⟨by omega, rfl, by simp [put_apply], by simp [put_apply], by simp [put_apply],
          by simp [put_apply]⟩⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
