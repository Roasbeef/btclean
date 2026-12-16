import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCopy

/-!
  # The retained bytes in the original locking object

  The first script is inline and its full length is known. Every kept
  subrange can thus be read directly from the original script.

  Checked claims:
  * The selected list slice agrees with the exact memory interval.
  * Appending a selected range changes only the low temporary area.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open BtcLean.Script (payToPubKeyHashScript)

/-- The precise source range pending at an insertion. -/
def lockSlice (hash : List UInt8) (idx n : Nat) : List UInt8 :=
  ((payToPubKeyHashScript hash).drop idx).take n

/-- An in-bounds range has the same byte count in the list and memory models. -/
theorem lockSlice_length (size : hash.length = 20) (fit : idx + n ≤ 25) :
    (lockSlice hash idx n).length = n := by
  rw [lockSlice, List.length_take, List.length_drop, Spend.keyHashLength size, Nat.min_eq_left]
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first object contains every in-bounds slice of the locking program. -/
theorem DeleteInputs.slice (h : DeleteInputs hash signature data m)
    (size : hash.length = 20) (fit : idx + n ≤ 25) :
    Core.ScriptRange m (lockAt idx) (lockAt (idx + n)) (lockSlice hash idx n) := by
  have bound : idx ≤ (payToPubKeyHashScript hash).length := by
    rw [Spend.keyHashLength size]
    omega
  have prog : Core.ScriptRange m (checkFrame + 56) (checkFrame + 81)
      (payToPubKeyHashScript hash) := by
    rw [Spend.keyHashEncoding size]
    exact h.code
  have len := lockSlice_length size fit
  refine ⟨?_, by omega, ?_⟩
  · rw [lockAt_toNat fit, lockAt_toNat (by omega), len, Nat.add_assoc]
  intro i hi
  have pos : i < ((payToPubKeyHashScript hash).drop idx).length := by
    rw [List.length_drop, Spend.keyHashLength size]
    omega
  rw [lockAt, (prog.drop bound).contents i pos]
  simp only [lockSlice, List.getElem_take]

omit supplied in
/-- All reads outside the low temporary area observe their previous
values after the count write and the following byte copy. -/
theorem deleteCopy_frame (fit : len + n ≤ 25)
    (copied : Core.Copy.Prefix (deleteCount m (len + n)) heap (lockAt idx) (resultAt len) n n) :
    Framed m heap deleteFrame 104 := by
  intro a k gap
  have dest : DisjointRead (resultAt len) n a k := by
    rw [resultAt, BitVec.add_assoc, show 72 + word len = word (72 + len) from
      (BitVec.ofNat_add _ _).symm]
    exact gap.storeField (72 + len) n (by omega)
  rw [copied.1 _ _ dest, deleteCount_frame _ _ _ _ (gap.storeField 100 4 (by decide))]

omit supplied in
/-- A write below the private guard is also confined to the combined
area of the deletion routine and its reader. -/
theorem localFrame (frame : Framed m heap deleteFrame 104) :
    Framed m heap deleteScratch 336 :=
  fun _ _ gap => frame _ _ (gap.storeField 112 104 (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
