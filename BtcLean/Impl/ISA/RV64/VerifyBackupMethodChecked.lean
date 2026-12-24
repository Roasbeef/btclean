import BtcLean.Impl.ISA.RV64.VerifyBackupMethodResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxVerified

/-!
  # Parsed RV64 signatures with the caller's original flags

  The encoding check has already accepted the signature. The linked
  checker still uses the lax parser. It passes the actual key, signing
  digest and shortened signature to the verification services.

  Checked claims:
  * Every admitted reply reaches the checked interpreter result byte.
  * A concrete reply exists for the same caller and decision.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open Core.SecpParse (Faithful LaxFields)
open KeyHash (AtEncoding CheckerRelease HelperReturned AtResult HashPost CheckerResumed)
open KeyHash.Lax
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All replies from parsing and verifying the operands of this call
produce the same decision in the original interpreter frame. -/
def MethodChecked (encode : Point → Vector UInt8 64) (compact : Nat → Nat → Vector UInt8 64)
    (flags : Flags) (hash signature key left right : List UInt8) (pad skip : Nat)
    (ptr address array : Word) (s first v x : State) (empty ok : Bool) : Prop :=
  ∃ entry p, Verified encode compact signature key left right pad skip x entry p ok ∧
    ∀ n y, Returned encode compact signature key left right pad skip x entry p n y ok →
      ∃ final, MethodResult flags hash signature key ptr address array s first v y empty ok final

/-- The service calls are inhabited and reach the observed decision at
the original interpreter call with the same saved stack and witness view. -/
theorem MethodChecked.witness
    (path : MethodChecked encode compact flags hash signature.data key.data left right pad skip
      ptr address array s first v x empty ok) :
    ∃ entry p n y final,
      Returned encode compact signature.data key.data left right pad skip x entry p n y ok ∧
      MethodResult flags hash signature.data key.data ptr address array s first v y empty ok
        final := by
  obtain ⟨invoked, ready, verified, after⟩ := path
  obtain ⟨n, reply, actual⟩ := verified.witness
  obtain ⟨last, done⟩ := after n reply actual
  exact ⟨invoked, ready, n, reply, last, actual, done⟩

/-- The verifier receives this returned digest, signature and parsed key.
Each admitted response gives the signature test in the original interpreter. -/
theorem HashEntry.methodChecked (rep : Faithful encode compact)
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (enc : AtEncoding hash signature.data key.data ptr address array z first site
      (lockingFrame flags s w))
    (request : MethodHash flags tx i coin hash signature.data key.data ptr address array
      first site v method q)
    (writes : KeyHash.LegacyWriter.ResultWrites q.mem x.mem)
    (start : CheckerResumed hash signature.data key.data ptr address array
      first.regs v.regs digest x)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key.data)
    (good : Spend.keyParses key.data = true)
    (pair : LaxFields signature.data.dropLast left right pad skip) :
    MethodChecked encode compact flags hash signature.data key.data left right pad skip
      ptr address array s first v x (tx.inputWitness i).isEmpty (KeyHash.returnedTest x) := by
  have limit := (seq.bounds signature (by simp)).2
  obtain ⟨entered, p, checked⟩ := KeyHash.Lax.verify start.after rep size shape limit good pair
  refine ⟨entered, p, checked, ?_⟩
  intro n y actual
  have back := actual.1
  exact h.methodResult seq pub enc request writes start checked.1.1 size back.pc
    back.restored back.frame _ back.result

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
