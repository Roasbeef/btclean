import BtcLean.Impl.ISA.RV64.EngineWitnessSigningResetReturn

/-!
  # The actual driver state following Reset

  Checked claims:
  * Both outer links and the spilled closure remain in the same memory.
  * The receiver is saved below the signing continuation.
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

/-- The saved receiver slot and the reset record lie within the
driver's stack and digest region. -/
theorem ResetReturn.frame (result : ResetReturn y z) :
    HashFrame y.mem z.mem := by
  intro a n stack digest
  rw [result.mem, resetMemory_frame _ _ a n digest]
  exact DisjointRead.read_store
    (stack.storeField (driverSP.toNat - 0x7000 + 96) 8 (by decide)) _ _

/-- The checked writes retain both links, the original closure
and the newly spilled digest address. -/
theorem ResetReturn.slots (result : ResetReturn y z) (state : HashState x y) :
    (readLE z.mem driverSP 8 = btcdRV64CalcSignatureHashBase + 502 ∧
      readLE z.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76) ∧
    readLE z.mem (driverSP + 144) 8 = x.regs 10 ∧
    readLE z.mem (driverSP + 96) 8 = hashPtr := by
  rw [result.mem]
  have frame := resetMemory_frame
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  simp only [readLE_store64]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, state.saved.1, state.saved.2, state.arg, and_self]

/-- The driver resumes with both earlier links, the installed
methods and the original closure after the actual digest writes. -/
theorem ResetReturn.ready (result : ResetReturn y z) (state : HashState x y) :
    HashState x z := by
  have keep := result.frame.kept
  have slots := result.slots state
  exact ⟨fun a n stack digest =>
      (result.frame a n stack digest).trans (state.frame a n stack digest),
    SigningSerial.after state.linked keep, state.methods.after keep,
    (keep _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      state.guard,
    result.caller, slots.1, slots.2.1⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
