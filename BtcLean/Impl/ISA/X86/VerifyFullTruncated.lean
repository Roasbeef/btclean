import BtcLean.Impl.ISA.X86.VerifyFullUnlock

/-!
  # The public x86-64 return with a full-length unlocking buffer

  A truncated first push exits before the verifier uses the locking
  script. The caller still has to supply the transaction, checker,
  witness and both scripts corresponding to the selected input.

  Checked claims:
  * The selected caller supplies the original arguments and witness header.
  * A failed first read through the consensus size bound reaches RET with
    zero in RAX and status 15 in the supplied four-byte slot.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages EvalImages
open Core.FullUnlock (src install span keep)
open KeyHash (flagRegisters flagMemory)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {sig pk tail : List UInt8} {op : UInt8}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

/-- The verifier starts at the loaded entry with its witness projection
and returns from the selected failed read, preserving the caller frame. -/
def Outcome (flags : Script.Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (out : State) : Prop :=
  let sig := input.scriptSig.code.val
  let empty := (tx.inputWitness i).isEmpty
  let pk := coin.output.scriptPubKey.code.val
  let m := install (flagMemory (Core.Legacy.image tx.body i coin) empty [] pk) sig
  let start : State := ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, m, 0x6000⟩
  Core.FullUnlock.Loaded m tx i input coin coreAMD64TransactionCheckerSlot
    coreAMD64CheckECDSASignatureBase 0x831710 coreAMD64CheckECDSASignature ∧
    flagRegisters flags 2 = 0x4900 ∧ (readLE m 0x4900 8 == readLE m 0x4908 8) = empty ∧
    Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 src sig start out ∧
    Returns permissions start (· = out) ∧ out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧
    GetOp.Restored (flagRegisters flags) out.regs ∧ out.regs 0 = 0 ∧
    (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15

/-- The original argument values, witness view and status slot accompany
a checked false return for any bounded script with a failed first read. -/
theorem truncated (flags : Script.Flags) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (sigEq : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (bad : Script.Token.read op tail = none)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    ∃ out, Outcome flags tx i input coin out := by
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let pk := coin.output.scriptPubKey.code.val
  let base := flagMemory raw empty [] pk
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  have entry := flagMemory.entry (sig := []) raw empty flags (by decide) small
  have args := Core.FullUnlock.loaded entry limits selected short small
    (span (by decide)) (span (by decide)) (span (by decide +kernel))
  have same := keep base short
  have witness :
      (readLE (install base input.scriptSig.code.val) 0x4900 8 ==
        readLE (install base input.scriptSig.code.val) 0x4908 8) = empty := by
    rw [same.read (span (by decide)), same.read (span (by decide))]
    exact (flagMemory.cursors raw empty [] small).1
  have bound : (op :: tail).length ≤ 10000 := by rwa [← sigEq]
  have addr : src.toNat = 0x14000 := rfl
  obtain ⟨warm, link⟩ := original bound small
  obtain ⟨out, path⟩ := Truncated.returns_truncated (r := flagRegisters flags) (f := .unknown)
    (context bound small) warm rfl link (flagRegisters.push flags).1 (unlocking bound small)
    (readable (by omega)) bound bad
  obtain ⟨last, trace, ret, step⟩ := path.checked
  obtain ⟨pc, tls, saved, no, status, _⟩ := path.readback
  refine ⟨out, args, rfl, witness, ?_⟩
  rw [sigEq]
  exact ⟨path, ⟨last, out, trace, ret, step, rfl⟩, pc, tls, saved, no,
    status (by change (0x4000 : BitVec 64) ≠ 0; decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
