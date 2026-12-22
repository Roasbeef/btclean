import RattleEncodingScript
import BtcLean.Impl.ISA.Spend.SignatureFlags

/-!
  # Consensus flag words and the two nil-error epilogues

  The consensus btcd flags leave both policy bits clear. The first
  bit tested is precisely DERSIG. Strict acceptance therefore takes
  the later low-S bypass. With DERSIG off the routine skips all bytes.

  Checked claims:
  * Every consensus flag word selects the matching encoding mode.
  * Any successful branch is equivalent to the interpreter's encoding
    success. All fifteen error sites correspond to its DER error.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

open BtcLean.Script.Interpreter (checkSignatureEncoding)

variable {sig : List UInt8} {flags : BtcLean.Script.Flags} {n : Nat} {pc : Word}

/-- The receiver load leaves the consensus word intact in register two. -/
theorem receiver_flags (loaded : readLE m (r 0) 4 = Spend.btcdFlagArgument flags) :
    withFlags m r 2 = Spend.btcdFlagArgument flags := by
  change resize false (readLE m (r 0) 4) = _
  rw [loaded]
  simp [resize, Spend.btcdFlagArgument]

/-- All seven consensus flags can vary. Only DERSIG enables the strict
check, and the later low-S policy branch is always disabled. -/
theorem consensus_bits (flags : BtcLean.Script.Flags) :
    checksHeader (Spend.btcdFlagArgument flags) = flags.derSig ∧
    (Spend.btcdFlagArgument flags).getLsbD 7 = false := by
  cases flags
  decide +revert +kernel

/-- The two entry points of the nil-error epilogues and all the
error-construction sites have the interpreter's exact outcomes. -/
def EncodingBranches (flags : BtcLean.Script.Flags) (sig : List UInt8) (pc : Word) : Prop :=
  (pc = btcdAMD64CheckSignatureEncodingBase + 1313 ↔ flags.derSig = false) ∧
  (pc = btcdAMD64CheckSignatureEncodingBase + 1323 ↔
    flags.derSig ∧ BtcLean.Script.isValidSignatureEncoding sig) ∧
  ((pc = btcdAMD64CheckSignatureEncodingBase + 1313 ∨
    pc = btcdAMD64CheckSignatureEncodingBase + 1323) ↔ checkSignatureEncoding flags sig = .ok ()) ∧
  (encodingErrorPC pc ↔ checkSignatureEncoding flags sig = .error .sigDer)

/-- A nonempty signature can only succeed or report the DER encoding
error. The linked branch alternatives distinguish precisely the two. -/
theorem encoding_branches (len : sig.length = n + 1)
    (skip : pc = btcdAMD64CheckSignatureEncodingBase + 1313 ↔ flags.derSig = false)
    (pass : pc = btcdAMD64CheckSignatureEncodingBase + 1323 ↔
      flags.derSig ∧ BtcLean.Script.isValidSignatureEncoding sig)
    (sites : pc = btcdAMD64CheckSignatureEncodingBase + 1313 ∨
      pc = btcdAMD64CheckSignatureEncodingBase + 1323 ∨ encodingErrorPC pc) :
    EncodingBranches flags sig pc := by
  have nonempty : sig.isEmpty = false := by
    cases sig with
    | nil => simp at len
    | cons => rfl
  have success : (pc = btcdAMD64CheckSignatureEncodingBase + 1313 ∨
      pc = btcdAMD64CheckSignatureEncodingBase + 1323) ↔ checkSignatureEncoding flags sig = .ok () := by
    rw [skip, pass, checkSignatureEncoding, nonempty]
    cases flags.derSig <;> cases BtcLean.Script.isValidSignatureEncoding sig <;> simp
  have failure : checkSignatureEncoding flags sig = .error .sigDer ↔
      ¬checkSignatureEncoding flags sig = .ok () := by
    unfold checkSignatureEncoding
    split <;> simp
  refine ⟨skip, pass, success, ?_⟩
  rw [failure, ← success]
  constructor
  · rintro error (rfl | rfl)
    · rw [encoding_error_sites.1] at error
      contradiction
    rw [encoding_error_sites.2] at error
    contradiction
  intro fail
  rcases sites with skip | pass | error
  · exact (fail (.inl skip)).elim
  · exact (fail (.inr pass)).elim
  exact error

#assert_axioms receiver_flags
#assert_axioms consensus_bits
#assert_axioms encoding_branches

end BtcLean.Impl.ISA.X86.Rattle
