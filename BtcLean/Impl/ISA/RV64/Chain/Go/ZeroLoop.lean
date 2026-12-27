import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # The loop of the Go compiler that clears memory on RV64

  The Go compiler clears a hash of 32 bytes with a loop. Each round clears eight
  bytes one by one.

  Checked claims:
  * `leads_zeroLoop`: the loop clears the range and changes nothing else.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State put put_apply reg storeLE readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- `n` stores of a zero byte through register `a`. -/
def zeroBytes (a : Nat) : Nat → Nat → Stretch → Stretch
  | _, 0, tail => tail
  | i, n + 1, tail => .next (.base (.sb a 0 (BitVec.ofNat 64 i))) 4 (zeroBytes a (i + 1) n tail)

/-- One round of the loop. Register `e` has the end of the range. -/
def zeroRound (a e : Nat) : Stretch :=
  zeroBytes a 0 8 (.next (.base (.addi a a 8#64)) 2
    (.last (.base (.bne e a 18446744073709551582#64)) 4))

variable {p : Permissions} {lib : Library} {post rest : State → Prop} {a e : Nat}
  {r : Nat → Word} {m : Memory} {pc dst : Word}

private theorem byte_clear (m : Memory) (x y : Word) :
    storeLE 1 m x (reg r 0) y = if y = x then 0 else m y := by
  have at_ : (y - x).toNat < 1 ↔ y = x := by
    constructor
    · intro h
      have := x.isLt
      have := y.isLt
      rw [BitVec.toNat_sub] at h
      exact BitVec.eq_of_toNat_eq (by omega)
    · rintro rfl
      simp
  simp only [storeLE, at_]
  split_ifs with h
  · subst h
    simp [reg]
  · rfl

private theorem owes_zeros {tail : Stretch} (a0 : a ≠ 0) (n i : Nat)
    (write : ∀ j < i + n, p.writable (r a + BitVec.ofNat 64 j)) {heap : Memory}
    (done : ∀ j < i, heap (r a + BitVec.ofNat 64 j) = 0)
    (other : ∀ x, (∀ j < i, x ≠ r a + BitVec.ofNat 64 j) → heap x = m x)
    (next : ∀ out, (∀ j < i + n, out (r a + BitVec.ofNat 64 j) = 0) →
      (∀ x, (∀ j < i + n, x ≠ r a + BitVec.ofNat 64 j) → out x = m x) →
      tail.owes p rest ⟨pc + BitVec.ofNat 64 (4 * n), r, out⟩) :
    (zeroBytes a i n tail).owes p rest ⟨pc, r, heap⟩ := by
  induction n generalizing i heap pc with
  | zero => simpa [zeroBytes] using next heap done other
  | succ n ih =>
    have ra : reg r a = r a := by rw [reg, ite_eq_right a0]
    refine ⟨⟨Nat.mod_one _, by have := (reg r a + BitVec.ofNat 64 i).isLt; omega,
      fun k lt => ?_⟩, ?_⟩
    · obtain rfl : k = 0 := by omega
      rw [ra]
      simpa using write i (by omega)
    · change (zeroBytes a (i + 1) n tail).owes p rest
        ⟨pc + BitVec.ofNat 64 4, r, storeLE 1 heap (reg r a + _) (reg r 0)⟩
      rw [ra]
      refine ih (i + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc]) ?_ ?_ ?_
      · intro j lt
        rw [byte_clear]
        by_cases eq : j = i
        · subst eq
          rw [ite_eq_left rfl]
        · split_ifs
          · rfl
          · exact done j (by omega)
      · intro x off
        rw [byte_clear, ite_eq_right (off i (by omega))]
        exact other x fun j lt => off j (by omega)
      · intro out all others
        have := next out (by rwa [Nat.add_right_comm, Nat.add_assoc] at all)
          (by rwa [Nat.add_right_comm, Nat.add_assoc] at others)
        rwa [show pc + BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * n) =
          pc + BitVec.ofNat 64 (4 * (n + 1)) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            congr 2; omega]

private theorem owes_clear (ea : e ≠ a) (a0 : a ≠ 0) (e0 : e ≠ 0)
    (write : Span p.writable (r a) 8)
    (next : ∀ out, Zeros out (r a) 8 → Changes [(r a, 8)] m out →
      rest ⟨if r e = r a + 8#64 then pc + 38#64 else pc, put r a (r a + 8#64), out⟩) :
    (zeroRound a e).owes p rest ⟨pc, r, m⟩ := by
  refine owes_zeros a0 8 0 write.2 (fun j no => absurd no (Nat.not_lt_zero j)) (fun _ _ => rfl)
    fun out all others => ?_
  have ua : reg r a = r a := by rw [reg, ite_eq_right a0]
  have ve : reg (put r a (r a + 8#64)) e = r e := by simp [reg, put_apply, e0, ea]
  have va : reg (put r a (r a + 8#64)) a = r a + 8#64 := by simp [reg, put_apply, a0]
  have := next out all fun x off => others x fun j lt eq => by
    have := off _ (List.mem_singleton.mpr rfl)
    have hit := hits_offset (a := r a) lt
    rw [Tokenizer.word, ← eq] at hit
    exact absurd hit (not_lt.mpr this)
  refine ⟨trivial, trivial, ?_⟩
  change rest ⟨if reg (put r a (reg r a + 8#64)) e != reg (put r a (reg r a + 8#64)) a then _
    else _, put r a (reg r a + 8#64), out⟩
  rw [ua, ve, va]
  convert this using 2
  by_cases h : r e = r a + 8#64
  · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
    change pc + _ + _ + _ = _
    simp only [BitVec.add_assoc]
    rfl
  · have : (r e != r a + 8#64) = true := by simpa using h
    rw [ite_eq_left this, ite_eq_right h]
    change pc + _ + _ + _ = _
    simp only [BitVec.add_assoc]
    exact BitVec.add_zero pc

/-- A loop of `k + 1` rounds clears its range of `n` bytes. -/
theorem leads_zeroLoop {i : CodeImage} (code : Loaded p i m) (off fuel k n : Nat)
    (decoded : stretch i.bytes [] off fuel = some (zeroRound a e))
    (even : Nat.beq (off % 2) 0 = true) (names : e ≠ a ∧ a ≠ 0 ∧ e ≠ 0)
    (count : n = 8 * (k + 1) ∧ n < 2 ^ 64)
    (at_ : pc = i.base + BitVec.ofNat 64 off) (at_a : r a = dst)
    (at_e : r e = dst + BitVec.ofNat 64 n) (write : Span p.writable dst n)
    (next : ∀ out, Zeros out dst n → Changes [(dst, n)] m out → Frozen p m out →
      Leads p lib ⟨pc + 38#64, put r a (dst + BitVec.ofNat 64 n), out⟩ post) :
    Leads p lib ⟨pc, r, m⟩ post := by
  subst at_
  obtain ⟨rfl, small⟩ := count
  obtain ⟨ea, a0, e0⟩ := names
  suffices ∀ rounds j, j + rounds = k → ∀ q heap, q a = dst + BitVec.ofNat 64 (8 * j) →
      (∀ i, i ≠ a → q i = r i) →
      Zeros heap dst (8 * j) → Changes [(dst, 8 * (k + 1))] m heap → Frozen p m heap →
      Leads p lib ⟨i.base + BitVec.ofNat 64 off, q, heap⟩ post from
    this k 0 (Nat.zero_add k) r m (by simpa using at_a) (fun _ _ => rfl)
      (fun _ no => absurd no (Nat.not_lt_zero _)) .refl .refl
  have step (j : Nat) : dst + BitVec.ofNat 64 (8 * j) + 8#64 =
      dst + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  have round (j : Nat) (lt : j ≤ k) (q : Nat → Word) (heap : Memory)
      (qa : q a = dst + BitVec.ofNat 64 (8 * j)) (others : ∀ i, i ≠ a → q i = r i)
      (zeros : Zeros heap dst (8 * j)) (changes : Changes [(dst, 8 * (k + 1))] m heap)
      (frozen : Frozen p m heap)
      (next : ∀ out, Zeros out dst (8 * (j + 1)) → Changes [(dst, 8 * (k + 1))] m out →
        Frozen p m out → Leads p lib
          ⟨if j = k then i.base + BitVec.ofNat 64 off + 38#64 else i.base + BitVec.ofNat 64 off,
            put r a (dst + BitVec.ofNat 64 (8 * (j + 1))), out⟩ post) :
      Leads p lib ⟨i.base + BitVec.ofNat 64 off, q, heap⟩ post := by
    have part : Part (dst + BitVec.ofNat 64 (8 * j), 8) (dst, 8 * (k + 1)) :=
      Part.at_ (s := (dst, 8 * (k + 1))) _ _ (by rw [BitVec.toNat_ofNat]; dsimp only; omega)
    refine leads_loaded (code.frozen frozen) [] off fuel _ decoded even rfl (owes_clear ea a0 e0
      (by rw [qa]; exact write.field _ _ (by omega)) ?_)
    intro out more only keep
    rw [qa] at more only
    rw [qa, others e ea, at_e, step]
    have whole : Zeros out dst (8 * (j + 1)) := by
      intro x lt
      by_cases old : x < 8 * j
      · rw [only _ fun s mem => ?_]
        · exact zeros x old
        obtain rfl := List.mem_singleton.mp mem
        have := dst.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · have := more (x - 8 * j) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
    have := next out whole (changes.trans (only.parts fun s mem => ⟨_, List.mem_singleton.mpr rfl,
      List.mem_singleton.mp mem ▸ part⟩)) (frozen.trans keep)
    have cond : dst + BitVec.ofNat 64 (8 * (k + 1)) = dst + BitVec.ofNat 64 (8 * (j + 1)) ↔
        j = k := by
      constructor
      · intro eq
        have same := congrArg BitVec.toNat eq
        have := dst.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at same
        omega
      · rintro rfl
        rfl
    have file : put q a (dst + BitVec.ofNat 64 (8 * (j + 1))) =
        put r a (dst + BitVec.ofNat 64 (8 * (j + 1))) := by
      funext i
      by_cases ia : i = a
      · simp only [put_apply, a0, ia, ite_false, ite_true]
      · simp only [put_apply, a0, ia, ite_false, others i ia]
    rw [file]
    simpa only [cond] using this
  intro rounds
  induction rounds with
  | zero =>
    intro j eq q heap qa others zeros changes frozen
    obtain rfl : j = k := eq
    refine round j le_rfl q heap qa others zeros changes frozen fun out zeros changes frozen => ?_
    rw [ite_eq_left rfl]
    exact next out zeros changes frozen
  | succ rounds ih =>
    intro j eq q heap qa others zeros changes frozen
    refine round j (by omega) q heap qa others zeros changes frozen fun out zeros changes frozen =>
      ?_
    rw [ite_eq_right (by omega)]
    refine ih (j + 1) (by omega) _ out ?_ (fun i ia => ?_) zeros changes frozen
    · simp only [put_apply, a0, ite_false, ite_true]
    · simp only [put_apply, a0, ia, ite_false]

end BtcLean.Impl.ISA.RV64.Go
