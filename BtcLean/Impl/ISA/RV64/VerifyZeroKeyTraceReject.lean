import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceCompare

/-!
  # Returning through both RV64 epilogues after a mismatch

  The interpreter releases the key hash reader before its return.
  VerifyScript then destroys the saved stack when P2SH is enabled
  and the active stack in both cases.

  Checked claims:
  * Both returns retire their checked final instruction. The reader,
    saved stack and active stack use the same release service.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v w z out call back result : State} {sig hash xs : List UInt8}
  {signature : Script.Token} {flags : Script.Flags}

/-- The checked return interval includes its decoded RET instruction. -/
theorem ZeroKeyTrace.ret (h : Returns permissions s (fun q => q = t)) :
    ZeroKeyTrace s t := by
  obtain ⟨_, _, run, _, last, rfl⟩ := h
  exact .block (run.tail last)

/-- The error branch frees the reader and retires the interpreter return. -/
theorem ZeroKeyMismatch.trace (h : ZeroKeyMismatch flags hash xs s v out) :
    ZeroKeyTrace v out := by
  obtain ⟨_, _, run, _, release, ret⟩ := h.1
  exact .trans (.block run) (.trans (.operand release) (.ret ret))

/-- The saved array and any nonempty signature it owns are released
through the checked destructor when the P2SH flag is set. -/
theorem ZeroKeyUnwind.trace (h : ZeroKeyUnwind flags xs s t) : ZeroKeyTrace s t := by
  obtain ⟨_, run, _, _, drop⟩ := h
  refine .trans (.block run) ?_
  unfold DropSavedZeroKey at drop
  split at drop
  · obtain ⟨_, item, array⟩ := drop
    refine .trans ?_ (.delete array)
    split at item
    · subst_vars
      exact .block .refl
    exact .delete item
  subst_vars
  exact .block .refl

/-- Both the conditional saved stack and the active stack are
destroyed before the checked final return to the original caller. -/
theorem ZeroKeyRejected.trace (h : ZeroKeyRejected flags xs out result) :
    ZeroKeyTrace out result := by
  obtain ⟨_, _, unwind, drop, ret, _⟩ := h
  exact .trans unwind.trace (.trans (.stack drop) (.ret ret))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
