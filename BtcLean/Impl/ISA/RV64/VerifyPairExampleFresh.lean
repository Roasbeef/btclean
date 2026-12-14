import BtcLean.Impl.ISA.RV64.VerifyPairExampleReply

/-!
  # RV64 storage for both one-byte copies

  The reader gets the replay address for a one-byte request. The
  allocator can also serve a larger first request from a separate
  virtual interval. Each stack allocation is disjoint from all
  storage still owned by the caller at its request.

  Checked claims:
  * Every first reader request below the 31-bit bound has fresh storage.
  * The two headers and both payloads occupy separate aligned slots.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

open Eval.Payload (withBuffer appending)
open StackCopy (beforeMove bothArrays)
open Tokenizer (word)

/-- Storage the interpreter keeps live during stack growth. -/
abbrev buffers := appending live 0x5800 0x5000 1 1

private theorem space {keep : Word → Prop} {ptr : Word} {n : Nat}
    (fit : ptr ≠ 0 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + n ≤ 0x81000000)
    (write : ∀ x : Word, ptr.toNat ≤ x.toNat → x.toNat < ptr.toNat + n →
      permissions.writable x)
    (free : ∀ x : Word, ptr.toNat ≤ x.toNat → x.toNat < ptr.toNat + n → ¬keep x) :
    Heap.Fresh keep permissions.readable permissions.writable 0 0 ptr n :=
  ⟨⟨fit.1, readable fit.2.2, interval (by omega) free⟩, interval (by omega) write,
    fit.2.1, by omega, fun _ h => by omega⟩

/-- The one-byte reader fits at 0x5000. All larger requests below
the ABI limit fit in a separate virtual interval. -/
theorem readerSpace {n : Nat} (bound : n < 2 ^ 31) :
    Heap.Fresh live permissions.readable permissions.writable 0 0 (readerPtr (word n)) n := by
  rw [readerPtr]
  split
  next h =>
    have value : n = 1 := by
      have ht := congrArg BitVec.toNat h
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    subst n
    apply space (by decide)
    · intro x lo hi
      change 0x5000 ≤ x.toNat at lo
      change x.toNat < 0x5000 + 1 at hi
      unfold permissions
      dsimp
      omega
    intro x lo hi
    change 0x5000 ≤ x.toNat at lo
    change x.toNat < 0x5000 + 1 at hi
    unfold live
    omega
  · apply space ⟨by decide, by decide, by change 0x1000000 + n ≤ _; omega⟩
    · intro x lo hi
      change 0x1000000 ≤ x.toNat at lo
      change x.toNat < 0x1000000 + n at hi
      unfold permissions
      dsimp
      omega
    intro x lo hi
    change 0x1000000 ≤ x.toNat at lo
    change x.toNat < 0x1000000 + n at hi
    unfold live
    omega

/-- The first header occupies 24 bytes outside the live reader. -/
theorem headerSpace :
    StackMove.Allocation (withBuffer live 0x5000 1) permissions 0x5600 := by
  apply space (by decide)
  · intro x lo hi
    change 0x5600 ≤ x.toNat at lo
    change x.toNat < 0x5600 + 24 at hi
    exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  intro x lo hi
  change 0x5600 ≤ x.toNat at lo
  change x.toNat < 0x5600 + 24 at hi
  unfold withBuffer live
  simp only [BitVec.toNat_sub, BitVec.reduceToNat]
  omega

/-- The first stack item has its own byte outside the header and reader. -/
theorem firstSpace :
    Heap.Fresh (StackCopy.withHeader (withBuffer live 0x5000 1) 0x5600)
      permissions.readable permissions.writable 0 0 0x5800 1 := by
  apply space (by decide)
  · intro x lo hi
    change 0x5800 ≤ x.toNat at lo
    change x.toNat < 0x5800 + 1 at hi
    exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  intro x lo hi
  change 0x5800 ≤ x.toNat at lo
  change x.toNat < 0x5800 + 1 at hi
  unfold StackCopy.withHeader withBuffer live
  simp only [BitVec.toNat_sub, BitVec.reduceToNat]
  omega

/-- The replacement array occupies 48 bytes outside the old one
and both one-byte buffers. -/
theorem largerSpace :
    Heap.Fresh (beforeMove buffers 0x5600 1) permissions.readable permissions.writable
      0 0 0x9400 48 := by
  apply space (by decide)
  · intro x lo hi
    change 0x9400 ≤ x.toNat at lo
    change x.toNat < 0x9400 + 48 at hi
    exact .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  intro x lo hi
  change 0x9400 ≤ x.toNat at lo
  change x.toNat < 0x9400 + 48 at hi
  unfold beforeMove buffers appending withBuffer live
  simp only [BitVec.toNat_sub, BitVec.reduceToNat]
  omega

/-- The second payload is a fresh byte separate from the reader,
first item and both array allocations. -/
theorem secondSpace :
    Heap.Fresh (bothArrays buffers 0x5600 0x9400 1) permissions.readable permissions.writable
      0 0 0x9600 1 := by
  apply space (by decide)
  · intro x lo hi
    change 0x9600 ≤ x.toNat at lo
    change x.toNat < 0x9600 + 1 at hi
    exact .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  intro x lo hi
  change 0x9600 ≤ x.toNat at lo
  change x.toNat < 0x9600 + 1 at hi
  unfold bothArrays beforeMove buffers appending withBuffer live
  simp only [BitVec.toNat_sub, BitVec.reduceToNat]
  omega

end BtcLean.Impl.ISA.RV64.VerifyPairExample
