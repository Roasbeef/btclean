import BtcLean.Impl.ISA.RV64.DeletionSite
import BtcLean.Impl.ISA.RV64.ExecutePatternMove

/-!
  # The header of a signature push on RV64

  pushEncoding writes one, two or three bytes before it copies the signature.
  The bytes depend on the length. This module runs that part of the routine
  for a buffer at any address.

  Checked claims:
  * The stores write exactly the header of the Script encoding.
  * The routine then finds that the buffer is large enough and goes to the
    copy.
-/

namespace BtcLean.Impl.ISA.RV64.Push

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {p : Permissions} {bytes : List UInt8} {m : Memory} {ptr sp : Word} {q : Nat → Word}

/-- The memory after the header stores of a signature of `n` bytes. -/
def header (m : Memory) (ptr : Word) (n : Nat) : Memory :=
  if n ≤ 75 then storeLE 1 m ptr (word n)
  else
    let mark := storeLE 1 m ptr (if n ≤ 255 then 76 else 77)
    let low := storeLE 1 mark (ptr + 1) (word n)
    if n ≤ 255 then low else storeLE 1 low (ptr + 2) (word n >>> 8)

/-- The header stores change only the bytes of the header. -/
theorem header_writes (limit : bytes.length ≤ 520) :
    Changes [(ptr, (signatureHeader bytes).length)] m (header m ptr bytes.length) := by
  rw [header, signatureHeader_length limit]
  have one (k off : Nat) (fits : off + 1 ≤ k) (m : Memory) (v : Word) :
      Changes [(ptr, k)] m (storeLE 1 m (ptr + BitVec.ofNat 64 off) v) :=
    .store (List.mem_singleton_self _) fits rfl _ _
  have first (k : Nat) (fits : 1 ≤ k) (m : Memory) (v : Word) :
      Changes [(ptr, k)] m (storeLE 1 m ptr v) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  split_ifs
  · exact first 1 (by decide) _ _
  · exact (first 2 (by decide) _ _).trans (one 2 1 (by decide) _ _)
  exact ((first 3 (by decide) _ _).trans (one 3 1 (by decide) _ _)).trans
    (one 3 2 (by decide) _ _)

private theorem low_byte (n : Nat) : (word n).truncate 8 = (UInt8.ofNat n).toBitVec := by
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

private theorem high_byte (n : Nat) (bound : n ≤ 520) :
    (word n >>> 8).truncate 8 = (UInt8.ofNat (n / 256)).toBitVec := by
  have div : word n >>> 8 = word (n / 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [div, low_byte]

private theorem byte_store (m : Memory) (a v : Word) (off at_ : Nat) (hoff : off < 3)
    (hat : at_ < 3) : storeLE 1 m (a + word off) v (a + word at_) =
      if at_ = off then v.truncate 8 else m (a + word at_) := by
  have same : (a + word at_ - (a + word off)).toNat < 1 ↔ at_ = off := by
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold storeLE
  by_cases eq : at_ = off
  · subst eq
    simp
  rw [ite_eq_right (fun h => eq (same.mp h)), ite_eq_right eq]

/-- The header stores write the header of the Script encoding. -/
theorem header_bytes (limit : bytes.length ≤ 520) :
    ∀ i (hi : i < (signatureHeader bytes).length),
      header m ptr bytes.length (ptr + word i) = (signatureHeader bytes)[i].toBitVec := by
  rw [header, signatureHeader_eq limit]
  have base (v : Word) (at_ : Nat) (hat : at_ < 3) : storeLE 1 m ptr v (ptr + word at_) =
      if at_ = 0 then v.truncate 8 else m (ptr + word at_) := by
    simpa only [word, BitVec.add_zero] using byte_store m ptr v 0 at_ (by decide) hat
  split_ifs <;> intro i hi <;> simp only [List.length_cons, List.length_nil] at hi
  all_goals
    try simp only [show (1 : Word) = word 1 from rfl, show (2 : Word) = word 2 from rfl]
    interval_cases i <;> (repeat rw [byte_store _ _ _ _ _ (by decide) (by decide)]) <;>
      rw [base _ _ (by decide)] <;>
      simp only [reduceCtorEq, Nat.reduceEqDiff, ↓reduceIte] <;>
      first | rfl | exact low_byte _ | exact high_byte _ limit

private theorem put {a pc value : Word} {post : State → Prop} {n : Nat} (off : Nat)
    (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (ex : TextAccess p btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (write : Span p.writable ptr n) (fits : off + 1 ≤ n) (at_ : a = ptr + BitVec.ofNat 64 off)
    (next : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding (storeLE 1 m a value) →
      CheckedArrives p ⟨pc, q, storeLE 1 m a value⟩ post) :
    DataAccess p.writable a 1 ∧ CheckedArrives p ⟨pc, q, storeLE 1 m a value⟩ post := by
  subst at_
  exact ⟨⟨Nat.mod_one _, write.field off 1 fits⟩,
    next (mapped.afterStore 1 value (Deletion.codeApart (write.field off 1 fits) ex.2))⟩

/-- The routine writes the header and takes the branch on sufficient capacity
with the length of the whole push. -/
theorem fill (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (ex : TextAccess p btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (stack : q 2 = sp) (at_ : q 10 = ptr) (read : Span p.readable sp 112)
    (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable ptr (Script.pushEncoding bytes).length)
    (gap : DisjointRead ptr (Script.pushEncoding bytes).length sp 112)
    (cap : readLE m (sp + 56) 8 = word (Script.pushEncoding bytes).length)
    (len : readLE m (sp + 104) 8 = word bytes.length) (limit : bytes.length ≤ 520) :
    CheckedArrives p ⟨btcdRV64PushEncodingBase + patternLink bytes.length, q, m⟩ (fun t =>
      t.pc = btcdRV64PushEncodingBase + 284 ∧ t.regs 2 = sp ∧ t.regs 27 = q 27 ∧
      t.regs 5 = word (signatureHeader bytes).length ∧
      t.regs 6 = word (Script.pushEncoding bytes).length ∧ t.regs 10 = ptr ∧
      t.regs 11 = word (Script.pushEncoding bytes).length ∧ t.regs 13 = word bytes.length ∧
      t.mem = header m ptr bytes.length) := by
  rw [signaturePush_length limit] at cap write gap
  simp only [patternLink, signatureHeader_length limit, signaturePush_length limit, header]
  have readLen : DataAccess p.readable (sp + 104) 8 :=
    Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  have readCap : DataAccess p.readable (sp + 56) 8 :=
    Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  have keep {n : Nat} (gap : DisjointRead ptr n sp 112) (off at_ : Nat) (fits : off + 1 ≤ n)
      (low : at_ + 8 ≤ 112) (m : Memory) (v : Word) :
      readLE (storeLE 1 m (ptr + BitVec.ofNat 64 off) v) (sp + BitVec.ofNat 64 at_) 8 =
        readLE m (sp + BitVec.ofNat 64 at_) 8 :=
    ((gap.storeField off 1 fits).field at_ 8 low).read_store m v
  have start {n : Nat} (gap : DisjointRead ptr n sp 112) (at_ : Nat) (fits : 1 ≤ n)
      (low : at_ + 8 ≤ 112) (m : Memory) (v : Word) :
      readLE (storeLE 1 m ptr v) (sp + BitVec.ofNat 64 at_) 8 =
        readLE m (sp + BitVec.ofNat 64 at_) 8 := by
    simpa only [BitVec.add_zero] using keep gap 0 at_ (by omega) low m v
  have total (k : Nat) : word k + word bytes.length = word (k + bytes.length) := by
    rw [word, word, word, BitVec.ofNat_add]
  by_cases short : bytes.length ≤ 75
  · simp only [ite_eq_left short] at cap write gap ⊢
    rv_block mapped
    simp only [at_, stack, len]
    refine ⟨readLen, ?_⟩
    apply put 0 mapped ex write (by omega) (BitVec.add_zero _).symm
    intro first
    rv_block first
    have size : readLE (storeLE 1 m ptr (word bytes.length)) (sp + 56) 8 =
        word (1 + bytes.length) := (start gap 56 (by omega) (by decide) m _).trans cap
    rw [stack, size, show (1 : Word) + word bytes.length = _ from total 1,
      ite_eq_left (by simp)]
    exact ⟨readCap, _, .refl, rfl, stack, rfl, rfl, rfl, at_, rfl, rfl, rfl⟩
  by_cases mid : bytes.length ≤ 255
  · simp only [ite_eq_right short, ite_eq_left mid] at cap write gap ⊢
    rv_block mapped
    simp only [at_]
    apply put 0 mapped ex write (by omega) (BitVec.add_zero _).symm
    intro first
    rv_block first
    simp only [at_, stack]
    have size : readLE (storeLE 1 m ptr 76) (sp + 104) 8 = word bytes.length :=
      (start gap 104 (by omega) (by decide) m 76).trans len
    rw [size]
    refine ⟨readLen, ?_⟩
    apply put 1 first ex write (by omega) rfl
    intro second
    rv_block second
    have size : readLE (storeLE 1 (storeLE 1 m ptr 76) (ptr + 1#64) (word bytes.length))
        (sp + 56) 8 = word (2 + bytes.length) := ((keep gap 1 56 (by omega) (by decide) _ _).trans
      (start gap 56 (by omega) (by decide) m 76)).trans cap
    rw [stack, size]
    refine ⟨readCap, ?_⟩
    rv_block second
    rw [show (2 : Word) + word bytes.length = _ from total 2, ite_eq_left (by simp)]
    exact ⟨ _, .refl, rfl, stack, rfl, rfl, rfl, at_, rfl, rfl, rfl⟩
  simp only [ite_eq_right short, ite_eq_right mid] at cap write gap ⊢
  rv_block mapped
  simp only [at_]
  apply put 0 mapped ex write (by omega) (BitVec.add_zero _).symm
  intro first
  rv_block first
  simp only [at_, stack]
  have size : readLE (storeLE 1 m ptr 77) (sp + 104) 8 = word bytes.length :=
    (start gap 104 (by omega) (by decide) m 77).trans len
  rw [size]
  refine ⟨readLen, ?_⟩
  apply put 1 first ex write (by omega) rfl
  intro second
  rv_block second
  simp only [at_]
  apply put 2 second ex write (by omega) rfl
  intro third
  rv_block third
  have size : readLE (storeLE 1 (storeLE 1 (storeLE 1 m ptr 77) (ptr + 1#64) (word bytes.length))
      (ptr + 2#64) (word bytes.length >>> 8)) (sp + 56) 8 = word (3 + bytes.length) :=
    (((keep gap 2 56 (by omega) (by decide) _ _).trans
    (keep gap 1 56 (by omega) (by decide) _ _)).trans
      (start gap 56 (by omega) (by decide) m 77)).trans cap
  rw [stack, size]
  refine ⟨readCap, ?_⟩
  rv_block third
  rw [show (3 : Word) + word bytes.length = _ from total 3, ite_eq_left (by simp)]
  exact ⟨ _, .refl, rfl, stack, rfl, rfl, rfl, at_, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Push
