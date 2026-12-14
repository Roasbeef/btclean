import BtcLean.Impl.ISA.X86.EngineWitnessEqualPass
import BtcLean.Impl.ISA.X86.EngineWitnessEqualReject

/-!
  # The selected x86-64 EQUALVERIFY endpoints

  Checked claims:
  * A mismatch returns the concrete boxed error all the way to the
    original Execute caller.
  * A match reaches the next Step with both original items and
    OP_CHECKSIG still unread.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The received digest comparison selects either the last locking
opcode or the public failure return in this execution. -/
def EqualEndpoint (m : Memory) (sig h : List UInt8) (signature key : Script.Token)
    (result : State) : Prop :=
  if Hash160.hash160 key.data = h then
    ∃ out, CheckReady m sig h signature key result out ∧ out.mem (0x9000 + word 24) = 172
  else ∃ final, EqualRejected m result final

/-- The same Step continuation chooses the next opcode or the
caller return from the actual interface pair. -/
theorem EqualReturns.endpoint (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key u y left right)
    (test : TestedEqual m sig h signature key s t v u)
    (call : EqualCall m sig h signature key z s)
    (origin : HashOrigin m i sig h heap) (env : Setup permissions live old m)
    (images : Images permissions live old m) (image : ParserImage permissions live m old 0x6000)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (ctx : ParseInput permissions live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h))
    (size : h.length = 20) (drop : DropImages permissions live old m) :
    EqualEndpoint m sig h signature key result := by
  unfold EqualEndpoint
  split
  next hit =>
    have fields := run.input done test call env image ctx
    obtain ⟨out, check⟩ := run.advance done hit fields origin env images image src ctx size call.2.1
    exact ⟨out, check, check.nextByte ctx size⟩
  next miss => exact run.reject done miss images drop

/-- Both outcomes retain all earlier reader, opcode and service
states, for every permitted sequence of private stack effects. -/
def EqualFinished (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  EqualThrough i count sig h signature key fun u =>
    ∀ left right : Memory, ∃ y result, VerifiedEqual m sig h signature key u y left right ∧
      EqualReturns y result ∧ EqualEndpoint m sig h signature key result

/-- For the selected input, Execute returns error 21 on a mismatching
key. Otherwise it reaches Step with the actual CHECKSIG byte. -/
theorem equalFinished (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    EqualFinished i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small short
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  have ctx := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) short
  rw [keyHashLength size] at ctx
  apply HashThrough.continueWith (equalVerified valid fit unlock size)
  rintro _ _ _ _ ⟨origin, t, v, out, z, back, kept, via, ready, items,
    pushed, trace, again, operands, code, s, step, last, u, call, test, responses⟩
  refine ⟨origin, t, v, out, z, back, kept, via, ready, items, pushed, trace, again, operands,
    code, s, step, last, u, call, test, fun left right => ?_⟩
  obtain ⟨y, done⟩ := responses left right
  obtain ⟨result, run⟩ := done.leave test call (DigestLayout.dispatchCode ok)
  exact ⟨y, result, done, run, run.endpoint done test call origin (DigestLayout.setup ok)
    (DigestLayout.executeCode ok) (DigestLayout.parser ok) src ctx size (DigestLayout.dropCode ok)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
