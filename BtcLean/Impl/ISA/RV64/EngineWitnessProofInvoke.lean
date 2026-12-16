import BtcLean.Impl.ISA.RV64.EngineWitnessProofRoute

/-!
  # The RV64 call to the cryptographic primitive

  Checked claims:
  * All nine argument registers read back from the key, DER prefix and returned digest.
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

/-- These are the three actual slices sent to ECDSAVerify. -/
def ProofArgs (c g : State) : Prop :=
  g.regs 10 = readLE c.mem (proofReceiver + 56) 8 ∧
  g.regs 11 = readLE c.mem (proofReceiver + 64) 8 ∧
  g.regs 12 = readLE c.mem (proofReceiver + 72) 8 ∧
  g.regs 13 = readLE c.mem (proofReceiver + 32) 8 ∧
  g.regs 14 = readLE c.mem (proofReceiver + 40) 8 ∧
  g.regs 15 = readLE c.mem (proofReceiver + 48) 8 ∧
  g.regs 16 = c.regs 10 ∧ g.regs 17 = c.regs 11 ∧ g.regs 8 = c.regs 12

/-- The dispatcher reaches the primitive in the original state chain. -/
structure ProofInvoke (c f g : State) : Prop where
  /-- The branch and argument loads are checked. -/
  trace : CheckedTrace permissions f g
  /-- The zero tag selects ECDSA. -/
  pc : g.pc = btcdRV64ECDSAVerifyBase
  /-- The call returns at +106. -/
  link : g.regs 1 = btcdRV64VerifySigCheckBase + 106
  /-- The stack and thread are established. -/
  caller : g.regs 2 = cryptoSP ∧ g.regs 27 = 0x6000
  /-- Both frame stores save the same return address. -/
  mem : g.mem = storeLE 8 f.mem cryptoSP (btcdRV64CheckSignatureBase + 54)
  /-- The earlier verification record supplies the arguments. -/
  args : ProofArgs c g

/-- The verifier uses the measured field values and preserves the
previous link on its way into the ECDSA primitive. -/
theorem ProofRoute.invoke (dispatch : ProofDispatch c e) (h : ProofRoute e f)
    (code : ProofCode f.mem btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck)
    (guard : readLE f.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ g, ProofInvoke c f g := by
  have tag : readLE f.mem (f.regs 10) 1 = 0 := by
    rw [h.mem, h.arg, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      dispatch.mem, proofPrepared_tag]
  obtain ⟨g, path, pc, link, top, thread, mem, args⟩ :=
    proofInvoke (r := f.regs) (sp := cryptoSP) code.1 code.2.1
      (by rw [h.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [h.caller.2, guard, h.caller.1]; decide)
      (h.caller.1.trans (by decide)) ⟨by decide, writable (by decide) (by decide)⟩
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (by rw [h.arg]; exact readable (by decide)) (by rw [h.arg]; decide)
      (by rw [h.arg]; exact separate (by decide) (by decide) (by decide)) tag
  rw [← h.pc] at path
  rw [h.link, BitVec.add_zero] at mem
  refine ⟨g, path, pc, link, ⟨top, thread.trans h.caller.2⟩, mem, ?_⟩
  rw [h.arg, h.mem, dispatch.mem] at args
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store] at args
  obtain ⟨kp, kl, kc, dp, dl, dc, _, _, _, hp, hl, hc⟩ :=
    proofPrepared_fields (m := c.mem) (r := c.regs)
  rw [kp, kl, kc, dp, dl, dc, hp, hl, hc] at args
  exact args

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
