import BtcLean.Impl.ISA.MultisigScene
import BtcLean.Impl.ISA.X86.ModelObjects

/-!
  # The example memory with an engine on x86-64

  This module adds an engine and its list of scripts to a memory below the arena. A
  function gives each word of them. The return address of the caller is on the stack.

  Checked claims:
  * Every aligned part of a word of the engine and of the list has its value.
  * The memory below the arena does not change, except for the records.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)

/-- The memory `low` with the words `E` of the engine and of the list behind it. -/
def grounded (E : Nat → Word) (low : Memory) : Memory := fun x =>
  let o := x.toNat - 0x4000000
  if x.toNat < 0x4000000 ∨ 0x40001e8 ≤ x.toNat then low x
  else (E (o / 8) >>> (8 * (o % 8))).truncate 8

/-- This memory at the entry of Execute. The return address of the caller is on the stack, and
the allocator has given away the objects of the engine. -/
def ground (E : Nat → Word) (low : Memory) : Memory :=
  arena.settle (storeLE 8 (grounded E low) (old + 200) 0x400000) 6070

/-- The caller has just called Execute, and the memory is `m`. -/
def executing (f : Flags) (m : Memory) : State :=
  ⟨btcdAMD64ExecuteBase, fun j => if j = 4 then old + 200 else if j = 14 then thread
    else if j = 0 then spot 0 else 0, f, m, tls⟩

/-- The inputs of Execute: everything below the arena except for the records, the stack bound of
the goroutine, and the list of scripts. -/
def issued (x : Word) : Prop :=
  ((x.toNat < 0x4000000 ∨ 0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) ∧
    ¬arena.Record x) ∨ 0x40001b8 ≤ x.toNat ∧ x.toNat < 0x40001e8

variable {E : Nat → Word} {low : Memory} {k n o w : Nat} {a x : Word}

/-- The memory outside the stack. -/
theorem ground_low (few : x.toNat < 0x7a0000000000) (free : ¬arena.Record x) :
    ground E low x = grounded E low x := by
  unfold ground
  rw [GoBump.settle_off free, storeLE, ite_eq_right]
  rw [BitVec.toNat_sub, show (old + 200).toNat = 0x7d00000000c8 from by decide]
  omega

/-- The memory below the arena is still there. -/
theorem ground_same (h : Lasting live old x) : ground E low x = low x := by
  obtain ⟨few, free⟩ := lasting_low h
  rw [ground_low (by omega) free, grounded]
  exact ite_eq_left (by omega)

/-- The memory above the frame of the caller is still there. -/
theorem ground_high (high : 0x7e0000000000 ≤ x.toNat) : ground E low x = low x := by
  unfold ground
  rw [GoBump.settle_off fun mine => by have := records mine; omega, storeLE, ite_eq_right, grounded]
  · exact ite_eq_left (.inr (Nat.le_trans (by decide) high))
  rw [BitVec.toNat_sub, show (old + 200).toNat = 0x7d00000000c8 from by decide]
  have := x.isLt
  omega

/-- The return address lies at the stack pointer. -/
theorem ground_back : readLE (ground E low) (old + 200) 8 = 0x400000 := by
  refine (Spend.TxRead.Spans.keep (P := fun x => 0x7d0000000000 ≤ x.toNat)
    (fun x high => GoBump.settle_off fun mine => ?_)
      (interval (a := old + 200) (by decide) fun x lo _ => ?_)).trans
        (Btcd.RiscV.readLE_store64 _ _ _)
  · have := records mine
    omega
  exact Nat.le_trans (by decide) lo

/-- The words in use. -/
theorem ground_used : arena.used (ground E low) = 6070 := by
  rw [GoBump.used, ground, (arena.settle_read _ _).1]
  decide

/-- The caches of the type assertions are valid. -/
theorem ground_cached : writerAssert.Cached permissions arena.heap (ground E low) :=
  (arena.settled usable.1).1

/-- The inputs of the example are inputs of Execute. -/
theorem issued_lasting (h : Lasting live old x) : issued x := .inl (lasting_low h)

/-- An input is not a record. -/
theorem issued_free (h : issued x) : ¬arena.Record x := by
  rcases h with few | high
  · exact few.2
  intro mine
  have := records mine
  omega

/-- A part of a word of the engine or of the list. -/
theorem ground_part (few : o + w ≤ 488) (one : o % 8 + w ≤ 8) :
    readLE (ground E low) (spot 0 + word o) w =
      (E (o / 8) >>> (8 * (o % 8))) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) := by
  refine Multisig.Scene.read_part (by omega) fun j lt => ?_
  have at_ : (spot 0 + word o + BitVec.ofNat 64 j).toNat = 0x4000000 + (o + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [ground_low (by omega) fun mine => by have := records mine; omega]
  unfold grounded
  dsimp only
  rw [at_, ite_eq_right (by omega), show 0x4000000 + (o + j) - 0x4000000 = o + j by omega,
    show (o + j) / 8 = o / 8 by omega, show (o + j) % 8 = o % 8 + j by omega, Nat.mul_add,
    BitVec.shiftRight_add]

/-- A word of the engine or of the list. -/
theorem ground_word (few : k < 61) :
    readLE (ground E low) (spot 0 + word (8 * k)) 8 = E k := by
  rw [ground_part (by omega) (by omega), show 8 * k / 8 = k by omega,
    show 8 * k % 8 = 0 by omega]
  exact (BitVec.and_allOnes).trans (BitVec.ushiftRight_zero _)

end BtcLean.Impl.ISA.X86.Model
