import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDriverReturn

/-!
  # The actual RV64 signer copies the returned digest

  Checked claims:
  * The saved result pointer selects all 32 bytes of the original allocation.
  * The final transfer retains the original executable signer, verifier and prior reads.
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

/-- The result allocation is above every protected read, and
its lower endpoint is the limit on the verifier's caller data. -/
theorem SignerSaved.copied (prior : SignerSaved m heap)
    (step : Framed heap scratch singlePtr 32) : SignerSaved m scratch := by
  apply prior.after
  · intro a k seen _
    apply step
    intro j hj
    have low := (seen.2 j hj).1
    have high : 0x4000000 ≤ singlePtr.toNat := by decide
    have top : singlePtr.toNat + 32 ≤ 2 ^ 64 := by decide
    rw [BitVec.toNat_sub]
    omega
  intro a k _ hi
  exact step a k (separate (by decide) (hi.trans (by decide)) (.inr hi))

/-- After the driver returns the actual signer copies 32 bytes from
its stack to the allocated slice reloaded at offset 232. -/
theorem DriverReturned.copied (result : DriverReturned m v z) :
    ∃ t, CheckedTrace permissions z t ∧ t.pc = btcdRV64CalcSignatureHashBase + 584 ∧
      (t.regs 2 = signingSP ∧ t.regs 27 = 0x6000) ∧
      Core.Copy.Prefix z.mem t.mem (signingSP + 8) singlePtr 32 32 := by
  have image := result.held.outer.code
  obtain ⟨s, start, pc, sp, gor, src, dst, stop, mem⟩ :=
    signerStart (r := z.regs) image.1 image.2.1
      (by rw [result.caller.1]; exact ⟨by decide, readable (by decide)⟩)
  rw [← result.pc] at start
  rw [result.caller.1] at sp src dst stop
  rw [result.held.result] at dst
  rw [← mem] at image
  have fresh : Allocated permissions (bufferLive signingSP singlePtr) signingSP singlePtr 32 :=
    bufferSpace (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t, path, pos, top, thread, copy⟩ :=
    signerCopy (s := s) (src := signingSP + 8) (dst := singlePtr) image.1 image.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (readable (by decide)) fresh.2.1
      (separate (by decide) (by decide) (by decide)) pc stop src dst
  rw [mem] at copy
  exact ⟨t, start.trans path, pos,
    ⟨top.trans sp, thread.trans (gor.trans result.caller.2)⟩, copy⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
