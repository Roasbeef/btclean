import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerImage

/-!
  # Testing the signature object after RV64 deletion

  Both scripts reside in the signature helper's frame. The count
  load here addresses the signature pattern, not the new locking script.

  Checked claims:
  * Deleted.pattern preserves the encoded count and allocation pointer.
  * releaseTest selects the exact cleanup path from the stored size.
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

/-- The global pointer and thread pointer have their original values. -/
def GlobalRegs (r q : Nat → Word) : Prop :=
  q 3 = r 3 ∧ q 4 = r 4

/-- Two segments that preserve both fixed registers compose. -/
theorem GlobalRegs.trans {p : Nat → Word} (first : GlobalRegs r q) (last : GlobalRegs q p) :
    GlobalRegs r p :=
  ⟨last.1.trans first.1, last.2.trans first.2⟩

/-- A full ABI restoration preserves both fixed registers. -/
theorem GlobalRegs.of_restored (keep : GetOp.Restored r q) : GlobalRegs r q :=
  ⟨keep.2.2.1, keep.2.2.2.1⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The locking-script publication leaves the adjacent signature
object's size word and any external data pointer unchanged. -/
theorem Deleted.pattern (h : Deleted hash signature s t)
    (old : PatternAt s.mem data n) : PatternAt t.mem data n := by
  obtain ⟨pos, bound, count, base, ptr⟩ := old
  exact ⟨pos, bound, (h.output.frame _ _ (away (by decide)) (away (by decide))).trans count,
    base, fun gt => (h.output.frame _ _ (away (by decide)) (away (by decide))).trans (ptr gt)⟩

omit supplied in
/-- The unsigned comparison of the physical size selects the release
call exactly when the encoded pattern has more than 28 bytes. -/
theorem releaseTest {bits : Word}
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (live : CheckLive array q bits) (count : q 10 = word removed)
    (pat : PatternAt m data n) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 396, q, m⟩ (fun t =>
      t.pc = coreRV64EvalCheckSigBase + (if n ≤ 28 then 406 else 594) ∧
      CheckLive array t.regs bits ∧ t.regs 24 = word removed ∧
      GlobalRegs q t.regs ∧ t.mem = m) := by
  obtain ⟨_, bound, len, _⟩ := pat
  obtain ⟨top, version, flags, sig, key, guard, err, dst, checker⟩ := live
  have limit := patternCount_small bound
  have value : (word (patternCount n)).toNat = patternCount n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_window mapped ex
  rw [top]
  erw [len]
  rw [Tokenizer.extend_small (by omega), value]
  refine ⟨access (by decide), _, .refl, ?_,
    ⟨top, version, flags, sig, key, guard, err, dst, checker⟩, count, ⟨rfl, rfl⟩, rfl⟩
  dsimp only
  simp only [patternCount, show (28 : Word).toNat = 28 from rfl, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
