import BtcLean.Impl.ISA.X86.VerifySuffixRoute

/-!
  # The Core x86-64 caller rejects a truncated suffix

  Both scripts may occupy the full consensus window. A nonempty
  sequence of data pushes precedes a failed token read. The verifier
  releases the reader, all payloads and the entire header array before
  returning to the caller of the selected transaction input.

  Checked claims:
  * The caller supplies the original scripts, checker, flags and witness.
  * The reached verifier returns false and stores status 15 in memory.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (readLE)
open SpendImages EvalImages
open Core.FullUnlock (install span keep)
open KeyHash (flagRegisters flagMemory)
open Script (Token)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

/-- The loaded input and its witness projection reach a failed read
after the decoded prefix and a checked false return with status 15. -/
def SuffixOutcome (flags : Script.Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (out : State) : Prop :=
  let sig := input.scriptSig.code.val
  let empty := (tx.inputWitness i).isEmpty
  let pk := coin.output.scriptPubKey.code.val
  let m := install (flagMemory (Core.Legacy.image tx.body i coin) empty [] pk) sig
  Core.FullUnlock.Loaded m tx i input coin coreAMD64TransactionCheckerSlot
    coreAMD64CheckECDSASignatureBase 0x831710 coreAMD64CheckECDSASignature ∧
    flagRegisters flags 2 = 0x4900 ∧ (readLE m 0x4900 8 == readLE m 0x4908 8) = empty ∧
    SuffixPath flags m sig out ∧ out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧
    GetOp.Restored (flagRegisters flags) out.regs ∧ out.regs 0 = 0 ∧
    (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15

/-- For any consensus flags, a failed token read after one to 1,000
nonempty pushes of at most 520 bytes each reaches the false verifier
return on the selected input, with both scripts bounded by 10,000 bytes. -/
theorem suffix (flags : Script.Flags) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (pos : 1 ≤ (Token.readAll input.scriptSig.code.val).length)
    (depth : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (invalid : ¬Spend.Parses input.scriptSig.code.val)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    ∃ out, SuffixOutcome flags tx i input coin out := by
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
  obtain ⟨_, _, _, failed⟩ := reachSuffix flags pos depth bounds invalid short small
  obtain ⟨out, path⟩ := failed.release (context short small) (original short small).2
    (resources short small flags)
  obtain ⟨_, _, _, _, _, pc, tls, saved, no, status, _⟩ := path.checked
  exact ⟨out, args, rfl, witness, path, pc, tls, saved, no,
    status (by change (0x4000 : BitVec 64) ≠ 0; decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
