import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteSlice

/-!
  # The exact bytes retained after one insertion

  The count word sits immediately above the inline result. The byte
  loop writes below that word and leaves both prior ranges readable.

  Checked claims:
  * Both local pointers and the input iterator survive the insertion.
  * The new result is the old result followed by the next original slice.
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

/-- The local start pointer, result pointer and iterator survive
the insertion. The result count increases by the pending width. -/
theorem DeleteLocals.copied (localAt : DeleteLocals m (lockAt (idx + n)) len)
    (copied : Core.Copy.Prefix (deleteCount m (len + n)) heap
      (lockAt idx) (resultAt len) n n) (fit : len + n ≤ 25) :
    DeleteLocals heap (lockAt (idx + n)) (len + n) := by
  have left := resultAt_toNat (by omega : len ≤ 25)
  have gap : DisjointRead (resultAt len) n deleteFrame 72 := by
    apply away
    rw [show deleteFrame.toNat = 29840 from rfl]
    omega
  have same : Framed m (deleteCount m (len + n)) (deleteFrame + 100) 4 :=
    deleteCount_frame _ _
  obtain ⟨a, b, c, _⟩ := localAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (copied.1 _ _ (gap.field 0 8 (by decide))).trans
      ((same _ _ (away (by decide))).trans a)
  · exact (copied.1 _ _ (gap.field 8 8 (by decide))).trans
      ((same _ _ (away (by decide))).trans b)
  · exact (copied.1 _ _ (gap.field 64 8 (by decide))).trans
      ((same _ _ (away (by decide))).trans c)
  have endAt : (deleteFrame + 100).toNat = 29940 := rfl
  have last : DisjointRead (resultAt len) n (deleteFrame + 100) 4 := away (by omega)
  rw [copied.1 _ _ last, deleteCount_value _ fit]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The copied result appends exactly the unsuppressed interval
to the previous output, even for the empty initial range. -/
theorem DeleteInputs.append (h : DeleteInputs hash signature data m)
    (old : Core.ScriptRange m (resultAt 0) (resultAt kept.length) kept)
    (copied : Core.Copy.Prefix (deleteCount m (kept.length + n)) heap
      (lockAt idx) (resultAt kept.length) n n)
    (size : hash.length = 20) (src : idx + n ≤ 25) (dst : kept.length + n ≤ 25) :
    Core.ScriptRange heap (resultAt 0) (resultAt (kept ++ lockSlice hash idx n).length)
      (kept ++ lockSlice hash idx n) := by
  have field := deleteCount_frame m (kept.length + n)
  have low : Framed m (deleteCount m (kept.length + n)) deleteFrame 104 :=
    fun _ _ gap => field _ _ (gap.storeField 100 4 (by decide))
  have sliceAt := (h.after (localFrame low)).slice size src
  have len := lockSlice_length size src
  have oldGap : DisjointRead (deleteFrame + 100) 4 (resultAt 0) kept.length := by
    apply away
    rw [resultAt_toNat (by decide), show (deleteFrame + 100).toNat = 29940 from rfl]
    omega
  have body : Core.Copy.Prefix (deleteCount m (kept.length + n)) heap (lockAt idx)
      (resultAt 0 + word kept.length) (lockSlice hash idx n).length
      (lockSlice hash idx n).length := by
    rw [len]
    exact copied
  have both : (kept ++ lockSlice hash idx n).length ≤ 25 := by
    rwa [List.length_append, len]
  exact body.appendRange (old.after fun _ hi => field.byte oldGap hi) sliceAt
    (by rw [resultAt_toNat (by decide)]; omega) (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
