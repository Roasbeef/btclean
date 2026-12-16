import BtcLean.Impl.ISA.X86.EngineWitnessSigningResetFrame

/-!
  # The stored SHA-256 state

  Checked claims:
  * The reached record contains the independent initial state.
  * The driver link survives the six object stores.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

private theorem clearZero {a dst : Word} (h : m a = 0) :
    storeLE 8 m dst 0 a = 0 := by
  unfold storeLE
  dsimp only
  split
  · simp
  exact h

/-- The allocator's original zeroed bytes survive the two stack writes. -/
theorem HashGrant.blank (grant : HashGrant scratch k y) (j : Nat) (hj : j < 120) :
    resetStack y.mem driverSP hashPtr (hashPtr + word j) = 0 :=
  ((resetStack_frame _).byte
    (show DisjointRead driverSP 104 hashPtr 120 from
      separate (by decide) (by decide) (by decide)) hj).trans (grant.zero _ hj)

/-- The four constant stores, two zero stores and the actual prior
allocation establish all eight independent words and a zero tail. -/
theorem HashGrant.initial (grant : HashGrant scratch k y) :
    HashInitial (resetMemory (resetStack y.mem driverSP hashPtr)) hashPtr := by
  apply HashInitial.of_pairs
  · unfold resetMemory clearPair resetWords
    iterate 5 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..
  · unfold resetMemory clearPair resetWords
    iterate 4 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..
  · unfold resetMemory clearPair resetWords
    iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..
  · unfold resetMemory clearPair resetWords
    iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..
  intro j lo hi
  apply clearZero
  apply clearZero
  have gap : DisjointRead hashPtr 32 (hashPtr + word 32) 88 :=
    separate (by decide) (by decide) (by decide)
  have kept := (resetWords_frame (resetStack y.mem driverSP hashPtr)).byte gap
    (show j - 32 < 88 by omega)
  rw [BitVec.add_assoc, show word 32 + word (j - 32) = word j by
    unfold word
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo]] at kept
  exact kept.trans (grant.blank _ hi)

/-- The nested link remains the checked driver continuation. -/
theorem resetMemory_link (m : Memory) :
    readLE (resetMemory (resetStack m driverSP hashPtr)) driverSP 8 =
      btcdAMD64DoubleHashRawBase + 69 := by
  rw [resetMemory_frame _ _ _ (separate (by decide) (by decide) (by decide))]
  exact readLE_store64 ..

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
