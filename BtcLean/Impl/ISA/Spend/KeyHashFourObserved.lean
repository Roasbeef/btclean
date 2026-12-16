import BtcLean.Impl.ISA.Spend.KeyHashPublicVerdicts
import BtcLean.Impl.ISA.Spend.KeyHashParseExitRV64
import BtcLean.Impl.ISA.Spend.KeyHashParseExitX86

/-!
  # Visible results of a P2PKH call

  A key hash mismatch produces EQUALVERIFY. The verifier otherwise
  reports success or a false stack item. btcd reports a nil error
  on success and a non-nil error on either failure.

  Checked claims:
  * Both public verifier status slots agree on the stage of failure.
  * Each returned state gives the same Boolean at its own public interface.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {method : UInt8} {block : BtcLean.Block}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

set_option maxRecDepth 65536


/-- The same four states return to their respective callers. The two
btcd error tests, the Core registers and the Core status words agree
on the result, including the failing comparison before CHECKSIG. -/
structure FourObserved (hash : List UInt8) (key : Token) (verdict : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- Control reaches each public caller. -/
  pc : rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000
  /-- Both verifier epilogues restore the saved registers and the x86-64 TLS base survives. -/
  restored : RV64.GetOp.Restored RV64.VerifySequenceFixture.regs rc.regs ∧
    xc.fsBase = 0x6000 ∧ X86.GetOp.Restored X86.Verify.SequencePool.registers xc.regs
  /-- All four result tests produce the specified verdict. -/
  values : (rv.regs 10 == 0) = verdict ∧ (x.regs 0 == 0) = verdict ∧
    (rc.regs 10 == 1) = verdict ∧ (xc.regs 0 == 1) = verdict
  /-- The Core return registers contain the same zero or one. -/
  bits : rc.regs 10 = (if verdict then 1 else 0) ∧ xc.regs 0 = rc.regs 10
  /-- Both status words report success, a false item or EQUALVERIFY. -/
  status :
    let code : BitVec 32 := if Hash160.hash160 key.data = hash then (if verdict then 0 else 2)
      else 11
    (Btcd.RiscV.readLE rc.mem 0x4000 4).truncate 32 = code ∧
    (Btcd.RiscV.readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 = code

/-- The caller observations from a matching hash carry the same
verdict, including a false item when either parser fails. -/
theorem PublicVerdicts.observed (h : PublicVerdicts tx i input hash verdict rv x rc xc)
    (same : Hash160.hash160 key.data = hash) :
    FourObserved hash key verdict rv x rc xc := by
  refine ⟨h.pc, h.restored, h.values, h.bits, ?_⟩
  dsimp only
  rw [ite_eq_left same]
  exact h.status

/-- The two checked parse rejection paths reach non-nil interfaces.
Paired with the two false Core verifier returns, they give the four
public results for the original matching input. -/
theorem PublicVerdicts.ofParse
    (r : RVParseExit tx i input hash false rv) (s : XParseExit tx i input hash false x)
    (coreR : rc.pc = 0x6200 ∧ RV64.GetOp.Restored RV64.VerifySequenceFixture.regs rc.regs ∧
      rc.regs 10 = 0 ∧ (Btcd.RiscV.readLE rc.mem 0x4000 4).truncate 32 = 2)
    (coreX : xc.pc = 0x5000 ∧ xc.fsBase = 0x6000 ∧
      X86.GetOp.Restored X86.Verify.SequencePool.registers xc.regs ∧ xc.regs 0 = 0 ∧
      (Btcd.RiscV.readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 = 2) :
    PublicVerdicts tx i input hash false rv x rc xc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, retR, _⟩ := r
  obtain ⟨_, _, _, _, _, _, _, _, _, retX, nilX⟩ := s
  obtain ⟨pc, tls, kept, bit, error⟩ := coreX
  exact .ofReturns retR retX nilX (by simp) (by simp) coreR pc ⟨tls, kept⟩ bit error

end BtcLean.Impl.ISA.Spend.KeyHashFixture
