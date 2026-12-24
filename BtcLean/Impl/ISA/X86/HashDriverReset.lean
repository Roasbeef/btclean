import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.HashInitial
import BtcLean.Impl.ISA.X86.ExecuteSigningResetExit
import BtcLean.Impl.ISA.X86.ExecuteSigningResetWords

/-!
  # The empty SHA-256 digest on x86-64

  The method Reset writes the initial chaining state and clears the two
  counters. On a zero object this gives the digest of the empty stream.

  Checked claims:
  * The stores stay inside the object.
  * The object then holds the initial state of SHA-256.
-/

namespace BtcLean.Impl.ISA.X86.HashDriver

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (clearPair resetWords)

variable {m heap : Memory} {ptr : Word}

/-- The memory after Reset. -/
def resetMemory (m : Memory) (ptr : Word) : Memory := clearPair (resetWords m ptr) ptr 96

private theorem words (m : Memory) (ptr : Word) : Changes [(ptr, 32)] m (resetWords m ptr) := by
  have put (off : Nat) (fits : off + 8 ≤ 32) (m : Memory) (v : Word) :
      Changes [(ptr, 32)] m (storeLE 8 m (ptr + BitVec.ofNat 64 off) v) :=
    .store (List.mem_singleton_self _) fits rfl m v
  have first := put 0 (by decide) m 0xbb67ae856a09e667
  rw [BitVec.add_zero] at first
  exact ((first.trans (put 8 (by decide) _ _)).trans (put 16 (by decide) _ _)).trans
    (put 24 (by decide) _ _)

private theorem counters (m : Memory) (ptr : Word) :
    Changes [(ptr + word 96, 16)] m (clearPair m ptr 96) := by
  have first : Changes [(ptr + word 96, 16)] m (storeLE 8 m (ptr + word 96) 0) :=
    .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  exact first.trans (.store (off := 8) (List.mem_singleton_self _) (by decide)
    (by rw [BitVec.add_assoc]; rfl) _ _)

private theorem inner (off n : Nat) (fits : off + n ≤ 120)
    (h : Changes [(ptr + word off, n)] m heap) : Changes [(ptr, 120)] m heap := by
  intro x out
  have far : 120 ≤ (x - ptr).toNat := out _ (List.mem_singleton_self _)
  refine h x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have bound := (x - ptr).isLt
  dsimp only
  rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
  omega

/-- The stores stay inside the object. -/
theorem resetMemory_changes (m : Memory) (ptr : Word) :
    Changes [(ptr, 120)] m (resetMemory m ptr) := by
  have start := inner (ptr := ptr) 0 32 (by decide) (by simpa [word] using words m ptr)
  exact start.trans (inner 96 16 (by decide) (counters _ _))

/-- A zero object becomes the digest of the empty stream. -/
theorem resetInitial (zero : ∀ j : Nat, j < 120 → m (ptr + word j) = 0) :
    HashInitial (resetMemory m ptr) ptr := by
  have form : resetMemory m ptr = storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 m (ptr + 0#64) 0xbb67ae856a09e667) (ptr + 8#64) 0xa54ff53a3c6ef372)
      (ptr + 16#64) 0x9b05688c510e527f) (ptr + 24#64) 0x5be0cd191f83d9ab) (ptr + 96#64) 0)
      (ptr + 104#64) 0 := by
    rw [BitVec.add_zero]
    rfl
  have first : readLE (resetMemory m ptr) (ptr + 0#64) 8 = 0xbb67ae856a09e667 := by
    rw [form]
    simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  rw [BitVec.add_zero] at first
  refine .of_pairs first ?_ ?_ ?_ fun j lo hi => ?_
  · change readLE _ (ptr + 8#64) 8 = _
    rw [form]
    simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  · change readLE _ (ptr + 16#64) 8 = _
    rw [form]
    simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  · change readLE _ (ptr + 24#64) 8 = _
    rw [form]
    simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  have gap : Clear [(ptr, 32)] (ptr + word j) 1 := .single fun k hk => by
    obtain rfl : k = 0 := by omega
    rw [BitVec.add_zero, BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    omega
  have kept := (words m ptr).byte gap (Nat.lt_succ_self 0)
  rw [show ptr + word j + word 0 = ptr + word j from BitVec.add_zero _, zero j hi] at kept
  simp only [resetMemory, clearPair, storeLE, kept]
  split_ifs <;> simp

end BtcLean.Impl.ISA.X86.HashDriver
