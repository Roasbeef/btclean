import BtcLean.Impl.ISA.RV64.VerifyFullUnlock

/-!
  # The public RV64 return with a full-length unlocking buffer

  The interpreter fails before inspecting the locking script. Its
  caller still supplies the actual selected transaction, locking
  script, amount and witness. The two initial fills are the only
  resolved service transitions on the path.

  Checked claims:
  * A failed first read through the 10,000-byte bound returns zero
    with status 15 at the original caller link.
  * Reading the returned Boolean agrees with the per-input Script verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full

open BtcLean.Impl.Btcd.RiscV
open SpendImages EvalImages Verify
open Core.FullUnlock (src install span keep)
open VerifyWitness (sp fill)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (frames access readable)
open Flagged (registers initial)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

/-- The verifier starts with the selected transaction and both scripts.
After two fills a checked return restores the caller and its frame. -/
def Outcome (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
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
    (∃ s, Memset.Via permissions fill respond [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, r, m⟩ s ∧ Returns permissions s (· = out)) ∧
    LockingRejected 15 sp r m out

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {coins : List Coin}
  {op : UInt8} {tail : List UInt8}

private theorem noDispatch (bad : Script.Token.read op tail = none) (large : 78 < op.toNat) :
    False := by
  have ok := Core.ReadResult.single (p := 0) (tail := tail) large
  rw [Core.ReadResult, Scan.read, bad] at ok
  exact (by decide : (1 : Word) ≠ 0) ok.1

/-- A failed first read on the selected input causes a checked rejection
for every bounded locking script, consensus flag set and witness. -/
theorem truncated (flags : Flags) (limits : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (bad : Script.Token.read op tail = none)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    ∃ out, Outcome flags tx i input coin out ∧ out.pc = 0x6200 ∧
      GetOp.Restored (registers flags) out.regs ∧ out.regs 10 = 0 ∧
      (readLE out.mem 0x4000 4).truncate 32 = 15 ∧
      (out.regs 10 != 0) = Script.scriptCheck flags coins i tx := by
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
  obtain ⟨mask, off, _⟩ := Flagged.masks flags
  have bound : (op :: tail).length ≤ 10000 := by rwa [← sig]
  have obj := loaded bound small
  have table := dispatch bound small
  have loc : src.toNat = 0x14000 := rfl
  have link : (0x6200 : Word) &&& ~~~1 = 0x6200 := by decide
  have fail : Spend.FirstFailure op tail 15 := .inl ⟨bad, rfl⟩
  obtain ⟨s, path, before, result, trace, ret, step, frame, verdict⟩ :=
    returns_badUnlock (flags := flags) (bias := 0) (r := r) ordered selected spent sig fail
      bound table.1 table.2.1.2.2 (table.2.1.2.1.storeField 32 112 (by decide))
      (fun large _ => (noDispatch bad large).elim) (access (by decide)) obj frames
      (environment bound small) VerifySequencePool.fills (ready bound small) rfl link off
      (readable (by omega)) (unlocking bound small)
  refine ⟨result, ?_, frame.1, frame.2.1, frame.2.2.1,
    frame.2.2.2.1 (by decide : (0x4000 : Word) ≠ 0), verdict⟩
  unfold Outcome
  rw [sig] at args view ⊢
  exact ⟨args, mask, addr, view, obj, ⟨s, path, before, result, trace, ret, step, rfl⟩, frame⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full
