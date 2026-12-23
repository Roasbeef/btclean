import BtcLean.Impl.ISA.RV64.VerifySuffixReturn

/-!
  # Public RV64 rejection after a complete unlocking prefix

  The verifier receives the selected transaction, coin, flags and
  actual witness with both full script buffers. It executes a nonempty
  prefix of data pushes, fails on the next read and destroys the stack.

  Checked claims:
  * For up to 1,000 positive pushes of at most 520 bytes each, a
    truncated suffix returns false with status 15 at the original link.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full

open BtcLean.Impl.Btcd.RiscV
open SpendImages EvalImages Verify
open Core.FullUnlock (install span keep)
open VerifyWitness (sp low fill)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Flagged (registers initial)
open BtcLean.Script (Flags Token)

set_option maxRecDepth 65536

/-- The checked return includes the actual inputs, populated-stack
failure path and preserved caller reads. -/
def SuffixOutcome (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (out : State) : Prop :=
  let r := registers flags
  let empty := (tx.inputWitness i).isEmpty
  let pk := coin.output.scriptPubKey.code.val
  let m := install (initial (Core.Legacy.image tx.body i coin) empty [] pk) input.scriptSig.code.val
  Core.FullUnlock.Loaded m tx i input coin (coreRV64TransactionCheckerVTableBase + 16)
    coreRV64CheckECDSASignatureBase 0x64ed34 coreRV64CheckECDSASignature ∧
    r 13 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    r 12 = Core.SequenceWitness.address ∧ WitnessView permissions m (Verify.selected 0 r) empty ∧
    Loaded permissions m 0 sp (r 15) fill ∧
    SuffixRun r m input.scriptSig.code.val out ∧ Returned r live m sp low false 15 out

/-- Any selected input with a malformed push following one to 1,000
complete positive data pushes returns zero with status 15. Both script
buffers may range up to the 10,000-byte limit. -/
theorem suffix {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
    (flags : Flags) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (pos : 1 ≤ (Token.readAll input.scriptSig.code.val).length)
    (limit : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬ Spend.Parses input.scriptSig.code.val) :
    ∃ out, SuffixOutcome flags tx i input coin out ∧ out.pc = 0x6200 ∧
      GetOp.Restored (registers flags) out.regs ∧ out.regs 10 = 0 ∧
      (readLE out.mem 0x4000 4).truncate 32 = 15 := by
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let pk := coin.output.scriptPubKey.code.val
  let m := initial raw empty [] pk
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let r := registers flags
  have entry := Flagged.entry (sig := []) raw empty flags (by decide) small
  have args := Core.FullUnlock.loaded entry limits selected short small
    (span (by decide)) (span (by decide)) (span (by decide +kernel))
  obtain ⟨addr, _, _, original⟩ := Flagged.witness raw empty flags [] small
  have view : WitnessView permissions (install m input.scriptSig.code.val)
      (Verify.selected 0 r) empty := by
    refine ⟨original.1, original.2.1, ?_⟩
    change (readLE _ 0x4900 8 == readLE _ 0x4908 8) = empty
    have same := keep m short
    rw [same.read (span (by decide)), same.read (span (by decide))]
    exact original.2.2
  obtain ⟨out, run, frame⟩ := suffixReturn flags short small pos limit bounds bad
  exact ⟨out, ⟨args, (Flagged.masks flags).1, addr, view, loaded short small, run, frame⟩,
    frame.1, frame.2.1, frame.2.2.1, frame.2.2.2.1 (by decide : (0x4000 : Word) ≠ 0)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full
