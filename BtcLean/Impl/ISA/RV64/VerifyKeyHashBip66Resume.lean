import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Select

/-!
  # The RV64 error from a failed strict check

  Core uses a nonnull error pointer in the P2PKH fixture. The
  strict failure writes SIG_DER before returning zero.

  Checked claims:
  * A failed strict call writes 23 and a successful one skips both policy paths.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}

/-- A failed check writes Core's signature DER error. A successful
check leaves the status field alone. -/
def report (m : Memory) (ok : Bool) : Memory :=
  if ok then m else storeLE 4 m 0x4000 23

/-- The success block sets the return value to one. Failure
reaches the guard check with zero already in the result register. -/
def Exit (ok : Bool) (s : State) : Prop :=
  if ok then s.pc = coreRV64CheckSignatureEncodingBase + 104
  else s.pc = coreRV64CheckSignatureEncodingBase + 106 ∧ s.regs 10 = 0

/-- After the strict call the two policy tests cannot change
success. Failure writes exactly four bytes before the epilogue. -/
theorem resume (image : Caller m) (live : EncodingLive r q)
    (mode : q 8 = argument flags) (status : q 18 = 0x4000)
    (value : q 10 = (if ok then 1 else 0)) :
    CheckedArrives permissions ⟨coreRV64CheckSignatureEncodingBase + 146, q, m⟩
      (fun t => Exit ok t ∧ EncodingLive r t.regs ∧ t.mem = report m ok) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨_, low, policy, _⟩ := masks flags
  rv_window mapped ex
  rw [value]
  cases ok
  · rw [ite_eq_left (by decide)]
    rv_window mapped ex
    rw [status, ite_eq_right (by decide)]
    rv_window mapped ex
    rw [status]
    have write : DataAccess permissions.writable 0x4000 4 :=
      ⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩
    refine resumeStore ex write mapped ?_
    intro current
    rv_window current ex
    exact ⟨_, .refl, show _ ∧ _ from ⟨rfl, rfl⟩, live, rfl⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [mode, low, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [mode, policy, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, live, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
