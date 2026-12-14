import BtcLean.Impl.ISA.RV64.ExecuteHashLeave

/-!
  # Comparing four bytes in btcd's linked RV64 runtime

  Checked claims:
  * Both pairs of byte loads are checked against their own readable
    ranges. Any mismatch reaches the shared return with a positive
    remaining count, and a match reaches the pointer updates.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra : Word} {s : State}


variable {a b : Word}

private theorem byteEq (m : Memory) (x y : Word) :
    readLE m x 1 = readLE m y 1 ↔ m x = m y := by
  rw [readByte, readByte]
  constructor
  · intro same
    have short := congrArg BitVec.toNat same
    apply BitVec.eq_of_toNat_eq
    simp at short
    omega
  · exact fun same => congrArg _ same

/-- A four-byte group either reaches the increment or branches to
the mismatch return without changing the input pointers or count. -/
theorem equalFour (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (left : Span p.readable a 4) (right : Span p.readable b 4)
    (fst : r 10 = a) (snd : r 11 = b) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 270, r, m⟩ (fun t =>
      t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = a ∧ t.regs 11 = b ∧ t.regs 12 = r 12 ∧ t.regs 23 = r 23 ∧
      ((t.pc = btcdRV64MemEqualBase + 318 ∧ ∀ j : Nat, j < 4 → m (a + word j) = m (b + word j)) ∨
       (t.pc = btcdRV64MemEqualBase + 354 ∧
         ¬∀ j : Nat, j < 4 → m (a + word j) = m (b + word j)))) := by
  rv_block mapped
  rw [fst, snd]
  refine ⟨⟨Nat.mod_one _, by simpa [word] using left.field 0 1 (by decide)⟩,
    ⟨Nat.mod_one _, by simpa [word] using right.field 0 1 (by decide)⟩,
    ⟨Nat.mod_one _, left.field 1 1 (by decide)⟩, ⟨Nat.mod_one _, right.field 1 1 (by decide)⟩, ?_⟩
  simp only [bne_iff_ne, ne_eq, byteEq, BitVec.reduceAdd]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (by simpa [word] using all 0 (by decide))⟩⟩
  rename_i same0
  rv_block mapped
  simp only [bne_iff_ne, ne_eq, byteEq, BitVec.reduceAdd]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (all 1 (by decide))⟩⟩
  rename_i same1
  rv_block mapped
  rw [fst, snd]
  refine ⟨⟨Nat.mod_one _, left.field 2 1 (by decide)⟩, ⟨Nat.mod_one _, right.field 2 1 (by decide)⟩,
    ⟨Nat.mod_one _, left.field 3 1 (by decide)⟩, ⟨Nat.mod_one _, right.field 3 1 (by decide)⟩, ?_⟩
  simp only [bne_iff_ne, ne_eq, byteEq, BitVec.reduceAdd]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (all 2 (by decide))⟩⟩
  rename_i same2
  rv_block mapped
  simp only [bne_iff_ne, ne_eq, byteEq, BitVec.reduceAdd]
  split
  · rename_i bad
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl,
      .inr ⟨rfl, fun all => bad (all 3 (by decide))⟩⟩
  rename_i same3
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, fst, snd, rfl, rfl, .inl ⟨rfl, ?_⟩⟩
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 from by omega) with rfl | rfl | rfl | rfl
  · simpa [word] using not_not.mp same0
  · exact not_not.mp same1
  · exact not_not.mp same2
  · exact not_not.mp same3

end BtcLean.Impl.ISA.RV64.Execute
