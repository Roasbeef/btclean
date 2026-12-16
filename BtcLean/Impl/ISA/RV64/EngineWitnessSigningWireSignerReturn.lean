import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSignerCopy

/-!
  # The checked RV64 ordinary signing return

  Checked claims:
  * The actual link restores the base verifier with a full slice of the selected legacy digest.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The real copy and epilogue retain the driver-entry verifier
frame, and the returned bytes match the driver's original stack result. -/
structure SignerReturned (m : Memory) (z c : State) : Prop where
  /-- The measured copy and return end at this exact state. -/
  path : ∃ t, CheckedTrace permissions z t ∧ Returns permissions t (· = c) ∧
    Core.Copy.Prefix z.mem c.mem (signingSP + 8) singlePtr 32 32
  /-- Control returns to the verifier's original continuation. -/
  pc : c.pc = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The caller stack and goroutine are restored. -/
  caller : c.regs 2 = removalSP ∧ c.regs 27 = 0x6000
  /-- All three return registers describe the allocated result. -/
  slice : c.regs 10 = singlePtr ∧ c.regs 11 = 32 ∧ c.regs 12 = 32
  /-- The verifier memory agrees with the hash driver's entry. -/
  outer : SignerSaved m c.mem
  /-- The slice contains all 32 bytes of the driver's digest. -/
  data : ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
    ShaReply.argument z.mem (z.regs 2 + 8) 32

/-- The ordinary signer restores the original verifier through
the saved return word, with the full digest in its returned slice. -/
theorem DriverReturned.signer (result : DriverReturned m v z) :
    ∃ c, SignerReturned m z c := by
  obtain ⟨t, step, pc, caller, copy⟩ := result.copied
  have outer := result.held.outer.copied copy.1
  have saved : readLE t.mem (t.regs 2) 8 = btcdRV64BaseSigVerifierVerifyBase + 76 := by
    rw [caller.1, copy.1 _ _ (separate (by decide) (by decide) (by decide)), result.held.signer]
  obtain ⟨a, c, path, fetched, leave, target, mem, sp, gor, addr, len, cap⟩ :=
    signerExit (r := t.regs) outer.code.1 outer.code.2.1
      (by rw [caller.1]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [caller.1]; exact ⟨by decide, readable (by decide)⟩) saved
  rw [← pc] at path
  rw [caller.1, copy.1 _ _ (separate (by decide) (by decide) (by decide)), result.held.result]
    at addr
  rw [caller.1] at sp
  refine ⟨c, ⟨t, step, ⟨a, c, path, fetched, leave, rfl⟩, mem.symm ▸ copy⟩, target,
    ⟨sp.trans (by decide), gor.trans caller.2⟩, ⟨addr, len, cap⟩, mem.symm ▸ outer, ?_⟩
  rw [mem, addr, len, result.caller.1]
  exact digestRead copy

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
