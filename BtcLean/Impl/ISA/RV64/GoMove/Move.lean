import BtcLean.Impl.ISA.RV64.GoMove.Down
import BtcLean.Impl.ISA.RV64.GoMove.Up

/-!
  # The memmove of the Go runtime on RV64

  The function copies pieces of 64, 32, 16 and 8 bytes in words if both
  pointers have the same distance from a multiple of eight. Otherwise it
  copies pieces of 8 bytes one byte at a time. The rest follows in pieces of 4
  and 1 bytes. The names of the theorems give the size of the next piece.

  Checked claims:
  * the function copies all bytes, returns, and changes no other byte
-/

namespace BtcLean.Impl.ISA.RV64.GoMove

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n k : Nat}

set_option maxRecDepth 65536

/-- One byte less remains. -/
private theorem less_one : BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 1) - 1#64 := by
  rw [BitVec.ofNat_add]
  exact (BitVec.add_sub_cancel _ _).symm

/-- The function takes the single bytes from the count at once. -/
private theorem Stage.minus {up : Bool} {c : Nat} (stage : Stage p m r n up k u heap)
    (le : c ≤ k) : u 12 - BitVec.ofNat 64 c = BitVec.ofNat 64 (k - c) := by
  conv_lhs => rw [stage.u12, ← Nat.sub_add_cancel le, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- The stage with the count that the function does not keep in a register. -/
private theorem Stage.split {up : Bool} {c : Nat} {v : Nat → Word}
    (stage : Stage p m r n up k u heap) (le : c ≤ k) (v10 : v 10 = u 10) (v11 : v 11 = u 11)
    (kept : Keeps [1, 2, 27] v u) :
    Stage p m r n up (k - c + c) (put v 12 (BitVec.ofNat 64 (k - c + c))) heap := by
  rw [Nat.sub_add_cancel le]
  exact stage.regs (by rv_fact) (by rv_fact) (by rw [stage.u12]; rfl) (by rv_keeps)

private theorem low (a : Word) : (a &&& 7#64).toNat = a.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

/-- The function compares the distances from a multiple of eight. -/
private theorem low_bits {a b : Word} : a &&& 7#64 = b &&& 7#64 ↔ a.toNat % 8 = b.toNat % 8 := by
  rw [← BitVec.toNat_inj, low, low]

/-- The function compares the distance with zero. -/
private theorem low_zero {a : Word} : a &&& 7#64 = 0#64 ↔ a.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, low]
  rfl

/-- Single bytes until the pointers are multiples of eight. A2 already has the
number of bytes after them. -/
private theorem bytes_up (call : Call p r n true) : ∀ j k u heap,
    Stage p m r n true (k + (j + 1)) (put u 12 (BitVec.ofNat 64 (k + (j + 1)))) heap →
    u 5 = BitVec.ofNat 64 (j + 1) → j < 7 → u 12 = BitVec.ofNat 64 k →
    ((u 10).toNat + (j + 1)) % 8 = 0 → ((u 11).toNat + (j + 1)) % 8 = 0 →
    Leads p lib ⟨532458#64, u, heap⟩ (Moved r m n) := by
  intro j
  induction j with
  | zero =>
    intro k u heap stage u5 lt u12 even even'
    obtain ⟨src, dst⟩ := stage.reach_up call (c := 1) (by omega)
    have code := stage.code
    simp only [GoMoveRV64.image] at code
    simp only [↓readPut] at src dst
    rv_run code
    refine words_up call (Stage.other_count (stage.next_up call (c := 1) (by omega)
      (v := put _ 12 (BitVec.ofNat 64 k)) ?_ ?_ ?_ ?_ ?_ (copy_bytes fun i lt => ?_)) ?_) ⟨?_, ?_⟩
    all_goals try simp only [↓readPut]
    all_goals try rv_fact
    · exact less_one
    · interval_cases i
      simp only [BitVec.add_zero]
    · rfl
    · rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
      omega
    · rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
      omega
  | succ j ih =>
    intro k u heap stage u5 lt u12 even even'
    obtain ⟨src, dst⟩ := stage.reach_up call (c := 1) (by omega)
    have code := stage.code
    simp only [GoMoveRV64.image] at code
    simp only [↓readPut] at src dst
    rv_run code
    have few : j < 6 := by omega
    rw [ite_eq_right (by clear * - few; interval_cases j <;> decide)]
    refine ih k _ _ (stage.next_up call (c := 1) (by omega)
      (v := put _ 12 (BitVec.ofNat 64 (k + (j + 1)))) ?_ ?_ ?_ ?_ ?_ (copy_bytes fun i lt => ?_))
      ?_ (by omega) ?_ ?_ ?_
    all_goals try simp only [↓readPut]
    all_goals try rv_fact
    · exact less_one
    · interval_cases i
      simp only [BitVec.add_zero]
    · clear * - few
      interval_cases j <;> rfl
    · rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
      omega
    · rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
      omega

/-- The part of the function that chooses the size of the pieces. -/
private theorem start_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) : Leads p lib ⟨532428#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact four_bytes_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
  rv_run code
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have same := low_bits.mp same
    rv_run code
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero := low_zero.mp zero
      exact words_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
        (Even.same ⟨zero, same ▸ zero⟩ (by rv_fact) (by rv_fact))
    · have some := mt low_zero.mpr some
      rv_run code 42
      obtain ⟨j, eq, lt⟩ : ∃ j, 8 - (u 10).toNat % 8 = j + 1 ∧ j < 7 :=
        ⟨8 - (u 10).toNat % 8 - 1, by omega, by omega⟩
      have few : 8#64 - (u 10 &&& 7#64) = BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [← eq, BitVec.toNat_sub, low, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [few, stage.minus (by omega)]
      refine bytes_up call j (k - (j + 1)) _ _ (stage.split (by omega) (by rv_fact) (by rv_fact)
        (by rv_fact)) (by rv_fact) lt (by rv_fact) ?_ ?_
      all_goals
        simp only [↓readPut]
        omega
  · exact eight_bytes_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))

/-- Single bytes until the pointers are multiples of eight. A2 already has the
number of bytes after them. -/
private theorem bytes_down (call : Call p r n false) : ∀ j k u heap,
    Stage p m r n false (k + (j + 1)) (put u 12 (BitVec.ofNat 64 (k + (j + 1)))) heap →
    u 5 = BitVec.ofNat 64 (j + 1) → j < 7 → u 12 = BitVec.ofNat 64 k →
    (u 10).toNat % 8 = (j + 1) % 8 → (u 11).toNat % 8 = (j + 1) % 8 →
    Leads p lib ⟨532860#64, u, heap⟩ (Moved r m n) := by
  intro j
  induction j with
  | zero =>
    intro k u heap stage u5 lt u12 even even'
    obtain ⟨src, dst⟩ := stage.reach_down call (c := 1) (by omega)
    have code := stage.code
    simp only [GoMoveRV64.image] at code
    simp only [↓readPut] at src dst
    rv_run code
    refine words_down call (Stage.other_count (stage.next_down call (c := 1) (by omega)
      (v := put _ 12 (BitVec.ofNat 64 k)) ?_ ?_ ?_ ?_ ?_ (copy_bytes fun i lt => ?_)) ?_) ⟨?_, ?_⟩
    all_goals try simp only [↓readPut]
    all_goals try rv_fact
    · exact less_one
    · interval_cases i
      simp only [BitVec.add_zero]
    · rfl
    · rw [BitVec.toNat_add, show (18446744073709551615#64).toNat = 18446744073709551615 from rfl]
      omega
    · rw [BitVec.toNat_add, show (18446744073709551615#64).toNat = 18446744073709551615 from rfl]
      omega
  | succ j ih =>
    intro k u heap stage u5 lt u12 even even'
    obtain ⟨src, dst⟩ := stage.reach_down call (c := 1) (by omega)
    have code := stage.code
    simp only [GoMoveRV64.image] at code
    simp only [↓readPut] at src dst
    rv_run code
    have few : j < 6 := by omega
    rw [ite_eq_right (by clear * - few; interval_cases j <;> decide)]
    refine ih k _ _ (stage.next_down call (c := 1) (by omega)
      (v := put _ 12 (BitVec.ofNat 64 (k + (j + 1)))) ?_ ?_ ?_ ?_ ?_ (copy_bytes fun i lt => ?_))
      ?_ (by omega) ?_ ?_ ?_
    all_goals try simp only [↓readPut]
    all_goals try rv_fact
    · exact less_one
    · interval_cases i
      simp only [BitVec.add_zero]
    · clear * - few
      interval_cases j <;> rfl
    · rw [BitVec.toNat_add, show (18446744073709551615#64).toNat = 18446744073709551615 from rfl]
      omega
    · rw [BitVec.toNat_add, show (18446744073709551615#64).toNat = 18446744073709551615 from rfl]
      omega

/-- The part of the function that chooses the size of the pieces. -/
private theorem start_down (call : Call p r n false)
    (stage : Stage p m r n false k u heap) : Leads p lib ⟨532834#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact four_bytes_down call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
  rv_run code
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have same := low_bits.mp same
    rv_run code
    refine leads_branch (fun zero => ?_) fun some => ?_
    · have zero := low_zero.mp zero
      exact words_down call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
        (Even.same ⟨zero, same ▸ zero⟩ (by rv_fact) (by rv_fact))
    · have some := mt low_zero.mpr some
      rv_run code 444
      obtain ⟨j, eq, lt⟩ : ∃ j, (u 10).toNat % 8 = j + 1 ∧ j < 7 :=
        ⟨(u 10).toNat % 8 - 1, by omega, by omega⟩
      have few : u 10 &&& 7#64 = BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [← eq, low, BitVec.toNat_ofNat]
        omega
      rw [few, stage.minus (by omega)]
      refine bytes_down call j (k - (j + 1)) _ _ (stage.split (by omega) (by rv_fact) (by rv_fact)
        (by rv_fact)) (by rv_fact) lt (by rv_fact) ?_ ?_
      all_goals
        simp only [↓readPut]
        omega
  · exact eight_bytes_down call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))

/-- `runtime.memmove` copies A2 bytes from A1 to A0. The two ranges may
overlap. -/
theorem leads_move (code : Loaded p (GoMoveRV64.image .memmove) m) (link : (r 1).toNat % 2 = 0)
    (count : r 12 = BitVec.ofNat 64 n) (small : n < 2 ^ 63)
    (src : Shown p.readable 1 (r 11, n)) (dst : Owned p.readable p.writable 1 (r 10, n)) :
    Leads p lib ⟨532416#64, r, m⟩ (Moved r m n) := by
  have all := code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine leads_branch (fun same => ?_) fun differ => ?_
  · rv_run code
    rv_go_return
    exact fun _ _ => rfl
  rv_run code
  refine leads_branch (fun none => ?_) fun some => ?_
  · rv_run code
    rv_go_return
    obtain rfl : n = 0 := by
      have := congrArg BitVec.toNat none
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    exact copy_zero
  rv_run code
  refine leads_branch (fun less => ?_) fun more => ?_
  · have call : Call p r n false := ⟨link, src, dst, small, less⟩
    rv_run code 418
    refine start_down call (.first all ?_ ?_ ?_ ?_)
    · simp only [↓readPut, place]
    · simp only [↓readPut, place]
    · simp only [↓readPut]
    · rv_keeps
  · have call : Call p r n true := ⟨link, src, dst, small, by
      have := mt BitVec.toNat_inj.mp differ
      simp only [ite_true]
      omega⟩
    refine start_up call (.first all ?_ ?_ count fun _ _ => rfl)
    · rw [place, Nat.sub_self, BitVec.add_zero]
    · rw [place, Nat.sub_self, BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.GoMove
