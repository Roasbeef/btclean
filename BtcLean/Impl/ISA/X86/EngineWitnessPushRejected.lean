import BtcLean.Impl.ISA.X86.EngineWitnessSigRejected
import BtcLean.Impl.ISA.Spend.KeyHashPushes
import BtcLean.Impl.ISA.X86.EngineWitnessPushInstalledReady

/-!
  # A false top item reaches the public rejection on x86-64

  Checked claims:
  * The false result returns ErrEvalFalse for the same selected script after either two
    nonempty pushes or an empty signature followed by a key.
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

/-- The false result returns ErrEvalFalse for the same selected script
after either two nonempty pushes or an empty signature followed by a key. -/
theorem SigStep.rejectForPushes {bits : Word}
    (state : SigStep m i sig h s e f last
      (sigRegisters i (Script.payToPubKeyHashScript h) bits) bits)
    (clean : ((bits.truncate 32).zeroExtend 64).getLsbD 5 = false)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (unlock : KeyHashPushes sig [signature, key]) (size : h.length = 20) :
    VerifierRejected m last := by
  obtain ⟨t, via, observed⟩ :=
    state.observeWith clean ok (installedInputsForPushes unlock size ok).2 size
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

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
