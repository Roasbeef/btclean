import BtcLean.Impl.ISA.RV64.EngineWitnessEqualPass
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualReject

/-!
  # The RV64 P2PKH branch at OP_EQUALVERIFY

  Checked claims:
  * A mismatch returns error 21 to the public Execute caller.
  * A match reaches the next Step with OP_CHECKSIG at cursor
    24 and the original two items. No signature check is claimed.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}

variable {y : State}

variable {stringScratch boxScratch : Memory}

variable {result final : State}


/-- The last byte of the same selected locking script is the
CHECKSIG opcode at the reached cursor. -/
theorem CheckReadyFrom.nextByte {init : Nat → Word}
    (ready : CheckReadyFrom m init sig h signature key result z)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    z.mem (0x9000 + word 24) = 172 := by
  have fit : 24 < (Script.payToPubKeyHashScript h).length := by rw [keyHashLength size]; decide
  rw [ready.2.1.kept.byte ctx.backing ctx.outside.1 fit, ctx.contents 24 fit]
  simp only [keyHashEncoding size, List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  simp [size]

/-- The clear-flags caller also reaches the final CHECKSIG byte. -/
theorem CheckReady.nextByte (ready : CheckReady m i sig h signature key result z)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20) :
    z.mem (0x9000 + word 24) = 172 :=
  CheckReadyFrom.nextByte ready ctx size

/-- Both outcomes start when executeOpcode returns to Step. Neither
branch assumes a signature result. -/
def EqualEndpoint (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (result : State) : Prop :=
  if Hash160.hash160 key.data = h then
    ∃ z, CheckReady m i sig h signature key result z ∧ z.mem (0x9000 + word 24) = 172
  else ∃ final, EqualRejected m result final

/-- Both branches begin with the Step that handled OP_EQUALVERIFY.
The reached pair of error words determines the checked continuation. -/
theorem EqualReturns.endpoint (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch)
    (call : EqualCall m i sig h signature key w v)
    (env : Setup permissions live old m) (images : Images permissions live old m)
    (image : ParserImage permissions live m old 0x6000)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h)) (size : h.length = 20)
    (table : Text.Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab m) :
    EqualEndpoint m i sig h signature key result := by
  unfold EqualEndpoint
  split
  next yes =>
    obtain ⟨z, ready⟩ := run.advance done yes call env images image ctx size
    exact ⟨z, ready, ready.nextByte ctx size⟩
  next no => exact run.reject done no images table

/-- The actual linked returns follow the same cryptographic replies
and the same verification test. Each service's scratch is independent. -/
def EqualFinishedIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  EqualThroughIn m i sig h signature key fun v =>
    ∃ s out u, ∀ stringScratch boxScratch : Memory, ∃ y result,
      VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch ∧
      EqualReturns y result ∧ EqualEndpoint m i sig h signature key result

/-- The same checkpoint in the original zero-filled caller. -/
def EqualFinished (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  EqualFinishedIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The selected public key and locking commitment determine whether
the real Execute caller receives error 21 or Step reaches CHECKSIG. -/
theorem equalFinishedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    EqualFinishedIn initial i sig h signature key := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  apply EqualThroughIn.continueWith (equalVerifiedIn valid fit unlock size ok)
  rintro w v call _ _ ⟨s, out, u, post⟩
  refine ⟨s, out, u, fun left right => ?_⟩
  obtain ⟨y, done⟩ := post left right
  obtain ⟨result, run⟩ := done.leave call
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
  exact ⟨y, result, done, run, run.endpoint done call (DigestLayout.setupIn ok).1 images
    (DigestLayout.imageIn ok) ctx size (Segment.Installed.mapped (i := 55) ok rfl)⟩

/-- The original caller specializes this path to its initial memory. -/
theorem equalFinished (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualFinished i count sig h signature key :=
  equalFinishedIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
