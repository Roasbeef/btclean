import BtcLean.Impl.ISA.Spend.MalformedConstructors
import BtcLean.Impl.ISA.RV64.VerifyTruncatedOutcome
import BtcLean.Impl.ISA.X86.VerifyTruncatedPublic

/-!
  # P2PKH rejection when the first unlocking push is truncated

  The Go constructors stop in the parser. Bitcoin Core calls EvalScript
  and reports a bad opcode. The four callers receive the same input,
  spent output, witness and flags. The Core caller reserves 3,840 bytes
  for scriptSig between its two script objects.

  Checked claims:
  * A failed first read reaches four finite checked public returns.
  * The btcd error objects contain 27 and both Core status words contain 15.
  * All four public decisions agree with the false per-input Script verdict.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Script
open SpendImages (coreAMD64VerifyScriptBase)
open X86.Verify.SequencePool (permissions)
open X86.Verify.SequencePool.KeyHash (flagRegisters flagMemory)
open X86.Verify.SequencePool.KeyHash.Backup (LoadedPair truncatedReturn_of_weight)
open RV64.VerifySplitFixture.Flagged (TruncatedOutcome existsTruncatedReturn_of_weight)

set_option maxRecDepth 65536

/-- The two constructor traces and both verifier returns at the selected
transaction, including the checked x86-64 RET and status reads. -/
def FourTruncatedObserved (mr mx : Memory) (flags : Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (rv : Btcd.RiscV.State) (x : X86.State)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let mem := flagMemory (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty sig pk
  let start : X86.State := ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, mem, 0x6000⟩
  Malformed.Constructors mr mx flags tx i input coin rv x ∧
    TruncatedOutcome flags tx i input coin rc ∧
    LoadedPair flags tx i input coin ∧
    X86.Verify.Truncated.Path permissions 0 X86.VerifyWitness.sp 0x6000 0xc0ffee 0x5000
      Core.SplitScript.src sig start xc ∧
    X86.Returns permissions start (· = xc) ∧
    rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧ xc.fsBase = 0x6000 ∧
    RV64.GetOp.Restored (RV64.VerifySplitFixture.Flagged.registers flags) rc.regs ∧
    X86.GetOp.Restored (flagRegisters flags) xc.regs ∧
    rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧ (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
    (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15

variable {mr mx : Memory} {flags : Flags} {tx : Tx} {block : BtcLean.Block}
  {coins : List Coin} {i : Nat} {input : TxIn} {coin : Coin} {hash tail : List UInt8}
  {op : UInt8} {rv rc : Btcd.RiscV.State} {x xc : X86.State}

/-- Both Go engines are nil, their non-nil errors contain code 27,
and Core returns false with status 15 on both processors. -/
theorem FourTruncatedObserved.readbacks
    (run : FourTruncatedObserved mr mx flags tx i input coin rv x rc xc) :
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧
    rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧ rv.regs 11 ≠ 0 ∧ x.regs 3 ≠ 0 ∧
    rv.regs 12 ≠ 0 ∧ x.regs 1 ≠ 0 ∧
    readLE rv.mem (rv.regs 12) 8 = 27 ∧ readLE x.mem (x.regs 1) 8 = 27 ∧
    rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧ (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
    (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15 := by
  obtain ⟨go, _, _, _, _, rpc, xpc, _, _, _, core⟩ := run
  obtain ⟨r, a, re, xe, ri, xi, rd, xd, rc', xc'⟩ := go.readbacks
  exact ⟨r, a, rpc, xpc, re, xe, ri, xi, rd, xd, rc', xc', core⟩

/-- A truncated first push in the concrete caller window forces four
checked rejections agreeing with scriptCheck for every flag set.
The two btcd callers may have arbitrary, independent initial memory. -/
theorem agree_truncated_four_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 3840) (bad : Token.read op tail = none)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let ok := scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      FourTruncatedObserved mr mx flags tx i input coin rv x rc xc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  have malformed : ¬Parses input.scriptSig.code.val := by
    rw [sig, parses_cons]
    rintro ⟨token, rest, first, _⟩
    rw [bad] at first
    contradiction
  have width : coin.output.scriptPubKey.code.val.length = 25 := by
    rw [pk, keyHashLength size]
  obtain ⟨no, rv, x, go, rok, xok⟩ := Malformed.both_of_weight mr mx flags weight member order
    selected spent malformed (by omega) (by omega) (by omega)
  obtain ⟨rc, core, rpc, rsaved, rz, rstatus, rbit⟩ := existsTruncatedReturn_of_weight flags
    weight member order selected spent sig bad (by rwa [← sig]) pk size
  obtain ⟨loaded, _, xc, path, xpc, tls, xsaved, xz, xstatus⟩ :=
    truncatedReturn_of_weight flags weight member order selected spent sig short bad pk size
  obtain ⟨last, trace, ret, step⟩ := path.checked
  refine ⟨no, rv, x, rc, xc, ⟨go, core, loaded, path, ⟨last, xc, trace, ret, step, rfl⟩,
    rpc, xpc, tls, rsaved, xsaved, rz, xz, rstatus, xstatus⟩, rok, xok, rbit, ?_⟩
  rw [xz, rstatus, xstatus, no]
  decide

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
