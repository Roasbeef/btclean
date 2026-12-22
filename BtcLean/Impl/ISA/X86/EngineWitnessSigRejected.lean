import BtcLean.Impl.ISA.X86.EngineWitnessSigObserve
import BtcLean.Impl.ISA.X86.EngineWitnessInstalledReady

/-!
  # Public x86-64 rejection after the nil CHECKSIG result

  Checked claims:
  * The checked terminal conversion also covers an initial OP_0.
  * DropN and the final condition check each use their own
    reached conversion.
  * The original Execute link returns ErrEvalFalse at depth zero.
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

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)


variable {f last : State}


/-- The public return is a checked RET through the original link,
with a boxed error 10 and false observed from the error interface. -/
def VerifierRejected (m : Memory) (last : State) : Prop :=
  ∃ before t, ViaErrors permissions (prior 5) (prior 5) respond last before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions before t ∧
    Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false t

/-- The false result returns ErrEvalFalse for the same selected script
after either two nonempty pushes or OP_0 followed by a key. -/
theorem SigStep.rejectInitial {bits : Word}
    (state : SigStep m i sig h s e f last
      (sigRegisters i (Script.payToPubKeyHashScript h) bits) bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (unlock : InitialPushSequence sig [signature, key]) (size : h.length = 20) :
    VerifierRejected m last := by
  obtain ⟨t, via, observed⟩ :=
    state.observeWith clean ok (installedInputsInitial unlock size ok).2 size
  obtain ⟨_, ret, _⟩ := state.fixed
  have clear := (objectsClear ret apart).1
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  have write : UserSpan permissions.writable (child old) 440 := writable (by decide) (by decide)
  have checks := terminalImages ok
  have drop := DigestLayout.dropCodeIn ok
  obtain ⟨u, box, result⟩ := observed.box checks drop read write stackClear clear
    ZeroNop.rejectLive (conversion t)
  obtain ⟨before, out, path, decoded, step, final⟩ :=
    result.finish (DigestLayout.executeCodeIn ok) drop checks read (by decide)
  exact ⟨before, out, ⟨t, via, box.append path⟩, decoded, step, final⟩

/-- The reached nil item gives a false Boolean. The real conversion,
condition check and enclosing returns forward error 10 to the caller. -/
theorem SigStep.rejectWith {bits : Word}
    (state : SigStep m i sig h s e f last
      (sigRegisters i (Script.payToPubKeyHashScript h) bits) bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    VerifierRejected m last := by
  exact SigStep.rejectInitial state clean ok (.inl unlock) size

/-- The original clear-flag caller receives error 10 through the public RET. -/
theorem SigStep.reject (state : SigStep m i sig h s e f last)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    VerifierRejected m last := by
  exact SigStep.rejectWith (bits := 0) (s := s) (e := e) (f := f)
    (by rw [sigRegisters_clear]; exact state) (by decide) ok unlock size

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
