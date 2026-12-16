import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxVerified
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortPublic

/-!
  # The RV64 lax verifier returns to the original caller

  One concrete sequence of service responses returns from the
  verifier, releases the same temporary objects and reaches the
  original public caller with its register and status restored.

  Checked claims:
  * The public state comes from the same reached verifier return.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Secp256k1
open LegacyWriter
open Short (Readback)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {ptr address array : Word}
  {hash signature key left right : List UInt8} {pad skip : Nat} {ok : Bool}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {t w x : State}

/-- Every admitted verification run resumes the same checker, releases
the signature and follows the interpreter through its public exit. -/
def Continuation (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (hash signature key left right : List UInt8) (pad skip : Nat)
    (ptr address array : Word) (t w x : State) (ok : Bool) : Prop :=
  ∃ v p, Verified encode sig signature key left right pad skip x v p ok ∧
    ∀ n o, Returned encode sig signature key left right pad skip x v p n o ok →
      ∃ final, AfterVerifier hash signature key ptr address array t w o ok final

/-- One reached verifier return and the corresponding helper and
interpreter exits join the original hash caller to the public result. -/
def Exit (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (hash signature key left right : List UInt8) (pad skip : Nat)
    (ptr address array : Word) (t w x : State) (ok : Bool) (final : State) : Prop :=
  ∃ v p n o, Returned encode sig signature key left right pad skip x v p n o ok ∧
    AfterVerifier hash signature key ptr address array t w o ok final

/-- All admissible public continuations admit a concrete path to the
caller with the same Boolean in x10 and the corresponding status word. -/
theorem Continuation.witness
    (path : Continuation encode sig hash signature key left right pad skip ptr address array
      t w x ok) :
    ∃ final, Exit encode sig hash signature key left right pad skip ptr address array
      t w x ok final ∧ Readback ok final := by
  obtain ⟨v, p, verified, exit⟩ := path
  obtain ⟨n, o, actual⟩ := verified.witness
  obtain ⟨final, after⟩ := exit n o actual
  have chain := after
  obtain ⟨_, _, _, _, _, done⟩ := chain
  exact ⟨final, ⟨v, p, n, o, actual, after⟩, done.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
