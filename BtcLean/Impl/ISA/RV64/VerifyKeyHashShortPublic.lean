import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortVerified
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPublicWitness

/-!
  # RV64 short-form verification at the public return

  Both the ordinary signing return and the missing-output SINGLE
  return rejoin their caller before the parser. Their final callers
  observe the same status and register convention.

  Checked claims:
  * All five service calls have a joint witness ending at the public caller.
  * The result restores the original caller and carries its Boolean and status.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.Legacy (caller)
open VerifySequenceFixture (regs)
open LegacyWriter (AfterVerifier HashCaller MessagePost HashThrough)
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {method : UInt8}
  {coins : List Coin} {block : BtcLean.Block} {sign pub : Script.Token}
  {x z p entry final : State}


/-- The original public caller reads the returned Boolean, recovers
the saved registers and sees the corresponding Script status. -/
def Readback (ok : Bool) (final : State) : Prop :=
  final.pc = 0x6200 ∧ GetOp.Restored regs final.regs ∧
    final.regs 10 = (if ok then 1 else 0) ∧
    (readLE final.mem 0x4000 4).truncate 32 = (if ok then 0 else 2)

variable [supplied : Core.CallerMemory (BitVec 64)]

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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
