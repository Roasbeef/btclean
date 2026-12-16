import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthFinish

/-!
  # Bounded and malformed INTEGER lengths

  Combine the actual width guard with both numeric loops and the
  payload comparison. The significant count starts after any zeros.

  Checked claims:
  * The first nonzero length byte leads either to the measured
    payload or to a checked rejection without reading that payload.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

variable {q : Nat → Word} {n : Nat} {t : State}

/-- A length wider than three significant bytes or an oversized
payload goes directly to the failure epilogue. -/
def LengthResult (first : Bool) (base : Word) (r : Nat → Word) (off total : Nat)
    (a : List UInt8) (t : State) : Prop :=
  if a.length < 4 ∧ off + a.length + natOfBytes a ≤ total then
    ContentAt first base r (off + a.length) (natOfBytes a) t
  else LaxFailure base r t

/-- Stepping past leading zeros preserves the result on the same caller. -/
theorem LengthResult.before (h : LengthResult first base q off total a t)
    (pre : LengthSaved first r q) : LengthResult first base r off total a t := by
  unfold LengthResult at *
  split at h <;> rename_i test
  · rw [ite_eq_left test]
    exact h.before pre
  rw [ite_eq_right test]
  exact h.before pre.caller

/-- A measured field of one to three digits enters the big-endian
loop and tests the resulting value against the remaining input. -/
theorem lengthNumeric (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word a.length)
    (field : FieldAt m (data + word off) a)
    (fit : off + a.length ≤ total) (bound : total ≤ 520)
    (pos : a ≠ []) (small : a.length < 4) :
    CheckedArrives p ⟨base + lengthSetup first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ LengthResult first base r off total a t) := by
  obtain ⟨ok, i, enter, pc, mem, thread, beginAt, fence, acc, after, pre⟩ :=
    lengthInit (f := f) (fs := fs) code ex src start count
  obtain ⟨_, j, loop, endPc, endMem, endThread, value, kept, save⟩ :=
    lengthBytes (f := i.flags) (fs := fs) code ex beginAt fence acc (read.field _ _ fit)
      field pos small
  rw [← pc, ← mem, ← thread] at loop
  have old := pre.trans save
  have lt : natOfBytes a < 2 ^ 64 := by
    apply (Secp256k1.natOfBytes_lt a).trans_le
    exact (Nat.pow_le_pow_right (by decide : 0 < 256) (show a.length ≤ 3 by omega)).trans
      (by decide)
  obtain ⟨_, t, check, same, intact, result⟩ :=
    lengthFinish (f := j.flags) (fs := fs) (n := natOfBytes a) code ex
      (old.1.trans len) (kept.trans after) value fit bound lt
  rw [← endPc, ← endMem, ← endThread] at check
  refine ⟨ok, t, enter.trans (loop.trans check), same, intact, ?_⟩
  apply LengthResult.before _ old
  simpa [LengthResult, small] using result

end BtcLean.Impl.ISA.X86.Eval.PubKey
