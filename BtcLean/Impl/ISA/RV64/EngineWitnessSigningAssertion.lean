import BtcLean.Impl.ISA.RV64.EngineWitnessSigningResetReady
import BtcLean.Impl.ISA.RV64.ExecuteSigningTableAnswer

/-!
  # The signing writer lookup in the selected RV64 caller

  Checked claims:
  * The initial digest leads to the measured acquire and cache miss.
  * The actual assertion call carries both mapped type arguments.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- After Reset, the installed driver's cold probe reaches the linked
assertion through the acquired cache pointer and loaded type record. -/
theorem ResetReturn.assertion (result : ResetReturn y z) (state : HashState x z) :
    ∃ d, WriterRequest permissions z d := by
  have driver := SigningSerial.driver state.linked
  have jump := state.methods.typeAssertTrampoline
  obtain ⟨d, req, _⟩ := driverRequest driver.1 driver.2.1 jump.1 jump.2.1 result.pc
    ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
    ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
    state.methods.writer state.methods.cache.1 state.methods.cache.2.1
  exact ⟨d, req⟩

/-- The actual call preserves the original driver words, executable
assertion image and stack guard, including the digest address. -/
theorem HashState.requested (state : HashState x z) (req : WriterRequest permissions z d) :
    HashState x d :=
  ⟨req.mem.symm ▸ state.frame, req.mem.symm ▸ state.linked, req.mem.symm ▸ state.methods,
    req.mem.symm ▸ state.guard, ⟨req.caller.1.trans state.caller.1,
      req.caller.2.trans state.caller.2⟩, req.mem.symm ▸ state.saved, req.mem.symm ▸ state.arg⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
