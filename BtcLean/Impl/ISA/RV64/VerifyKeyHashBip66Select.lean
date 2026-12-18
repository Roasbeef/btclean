import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Flags

/-!
  # The RV64 call to the strict encoding helper

  The length comes from the two header words. An empty vector
  skips every flag check.

  Checked claims:
  * The checked prologue selects the strict entry exactly when required.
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

/-- The strict call passes the original two pointers and leaves
the argument and status pointer in callee-saved registers. Every
other path skips directly to the successful epilogue. -/
def Selected (f : Flags) (ptr : Word) (n : Nat) (s : State) : Prop :=
  if required f n then
    s.pc = coreRV64IsValidSignatureEncodingBase ∧
    s.regs 1 = coreRV64CheckSignatureEncodingBase + 146 ∧
    s.regs 10 = ptr ∧ s.regs 11 = ptr + word n ∧
    s.regs 8 = argument f ∧ s.regs 18 = 0x4000
  else s.pc = coreRV64CheckSignatureEncodingBase + 104

/-- The checked caller loads the two vector pointers before
selecting the strict helper using the original consensus word. -/
theorem select (image : Caller m) (top : r 2 = checkFrame)
    (mode : r 11 = argument flags) (status : r 12 = 0x4000)
    (vector : SignatureHeader (firstSpills m r) (r 10) ptr n) (bound : n ≤ 520)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64CheckSignatureEncodingBase, r, m⟩ (fun t =>
      Selected flags ptr n t ∧ EncodingLive r t.regs ∧ t.mem = signatureSpills m r) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨first, last, lo, hi⟩ := vector
  rv_window mapped ex
  rv_stores mapped ex as init with [top]
  refine ⟨hi, lo, ?_⟩
  erw [last, first]
  rv_stores init ex as middle with []
  refine ⟨access (by decide), ?_⟩
  change readLE m (coreRV64CheckSignatureEncodingBase + 7061726#64) 8 = 0x6028 at cell
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, cell]
  rv_stores middle ex as saved with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores saved ex as current with []
  by_cases empty : n = 0
  · subst n
    rw [show ptr + word 0 = ptr from BitVec.add_zero _, ite_eq_left (by simp)]
    refine ⟨_, .refl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rw [Selected, ite_eq_right (by simp [required])]
    rfl
  rw [ite_eq_right (by simpa only [beq_iff_eq] using (payloadDistinct ptr
    (Nat.zero_lt_of_ne_zero empty) bound).symm)]
  obtain ⟨der, low, policy, _⟩ := masks flags
  rv_window current ex
  rw [mode, der]
  by_cases enabled : flags.derSig = true
  · rw [ite_eq_left enabled, ite_eq_left (by decide)]
    rv_window current ex
    refine ⟨_, .refl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rw [Selected, ite_eq_left (by simp [required, enabled, empty])]
    exact ⟨rfl, rfl, rfl, rfl, rfl, status⟩
  rw [ite_eq_right enabled, ite_eq_right (by decide)]
  rv_window current ex
  rw [mode, low, ite_eq_right (by decide)]
  rv_window current ex
  rw [policy, ite_eq_left (by decide)]
  refine ⟨_, .refl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [Selected, ite_eq_right (by simp [required, enabled])]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
