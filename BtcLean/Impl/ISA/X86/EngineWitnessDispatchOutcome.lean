import BtcLean.Impl.ISA.X86.EngineWitnessDispatchNegative
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchAccept

/-!
  # The stack and public result for a parsed signature

  Checked claims:
  * A failed equation selects a nil item without calling the one-byte allocator.
  * The final checked RET delivers the same Boolean on either path.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


open BtcLean.Impl.ISA.RV64.EngineWitness (Segment prior)

variable {verdict : Bool} {last result : State}

/-- With a true verification result, the handler obtains one fresh
byte and publishes its slice. A false result publishes nil directly. -/
def DispatchPublished (m : Memory) (i : Nat) (sig hash : List UInt8) (signature : Script.Token)
    (verdict : Bool) (scratch : Memory) (a t last : State)
    (init : Nat → Word := Split.regs i (Script.payToPubKeyHashScript hash))
    (bits : Word := 0) : Prop :=
  if verdict then
    ∃ k g y f, TrueRequest signature t k ∧ TrueGrant scratch k g ∧ TrueReady a g y bits ∧
      AcceptedKept t.mem y.mem ∧ TrueStep m i sig hash a y f last init bits
  else ∃ f, SigStep m i sig hash a t f last init bits

/-- The final RET restores the measured caller with depth zero. The
interface is nil on true and contains error ten on false. -/
def DispatchResult (m : Memory) (verdict : Bool) (result : State) : Prop :=
  if verdict then Accepted live m old 0 (window 0) 0x7318 0x5000 0x6000 true result
  else Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false result

/-- The true path calls the DropN conversion. The false path must
also box error ten. Both retire the original public RET. -/
def DispatchOutcome (m : Memory) (verdict : Bool) (last result : State) : Prop :=
  ∃ before,
    (if verdict then ViaConversion permissions (prior 5) respond
        (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 last before
     else ViaErrors permissions (prior 5) (prior 5) respond last before) ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions before result ∧ DispatchResult m verdict result ∧
    (result.regs 0 == 0) = verdict ∧ (verdict = true → result.mem acceptedPtr = 1)

/-- The bit returned to the original handler selects the corresponding
active item, and the public nil test agrees with that bit at depth zero. -/
theorem DispatchHandler.finishWith {bits : Word}
    (entered : DispatchHandler a t signature bits)
    (mask : ((bits.truncate 32).zeroExtend 64).getLsbD 9 = false)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (call : CheckSigCall m sig hash signature key z a) (code : CheckSigCode a.mem)
    (fixed : SigConstructor m (sigRegisters i (Script.payToPubKeyHashScript hash) bits) sig a.mem)
    (bit : t.regs 0 = parseBit verdict)
    (ok : Segment.Installed m (DigestLayout.parts i n sig (Script.payToPubKeyHashScript hash)))
    (unlock : PushSequence sig [signature, key]) (size : hash.length = 20) (scratch : Memory) :
    ∃ last result, DispatchPublished m i sig hash signature verdict scratch a t last
        (sigRegisters i (Script.payToPubKeyHashScript hash) bits) bits ∧
      DispatchOutcome m verdict last result := by
  cases verdict with
  | false =>
    obtain ⟨f, last, step⟩ := entered.negativeWith mask bit code call fixed ok size
    obtain ⟨before, result, trace, decoded, ret, rejected⟩ := step.rejectWith clean ok unlock size
    refine ⟨last, result, ⟨f, step⟩, before, trace, decoded, ret, rejected, ?_, by simp⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, test⟩ := rejected
    exact test
  | true =>
    obtain ⟨k, request⟩ := entered.requestWith bit code call ok
    obtain ⟨g, grant⟩ := request.grant scratch
    obtain ⟨y, ready, held⟩ := grant.readyWith request entered code
    obtain ⟨f, last, step⟩ := ready.publishWith call code fixed ok size
    obtain ⟨result, before, trace, decoded, ret, accepted, one⟩ :=
      step.acceptWith clean ok unlock size
    refine ⟨last, result, ⟨k, g, y, f, request, grant, ready, held, step⟩,
      before, trace, decoded, ret, accepted, ?_, fun _ => one⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, test⟩ := accepted
    exact test

/-- The clear-flag caller receives the same public verdict after either publication. -/
theorem DispatchHandler.finish (entered : DispatchHandler a t signature)
    (call : CheckSigCall m sig hash signature key z a) (code : CheckSigCode a.mem)
    (fixed : FromConstructor m i sig hash a.mem) (bit : t.regs 0 = parseBit verdict)
    (ok : Segment.Installed m (DigestLayout.parts i n sig (Script.payToPubKeyHashScript hash)))
    (unlock : PushSequence sig [signature, key]) (size : hash.length = 20) (scratch : Memory) :
    ∃ last result, DispatchPublished m i sig hash signature verdict scratch a t last ∧
      DispatchOutcome m verdict last result :=
  by
    have done := entered.finishWith (by decide) (by decide) call code
      (by rw [sigRegisters_clear]; exact fixed) bit ok unlock size scratch
    rw [sigRegisters_clear] at done
    exact done

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
