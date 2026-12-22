import BtcLean.Impl.ISA.Spend.MalformedConstructors
import BtcLean.Impl.ISA.RV64.VerifyFullTruncated
import BtcLean.Impl.ISA.X86.VerifyFullTruncated
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # Four public rejections through the full unlocking script bound

  Only the first read needs to fail. No signature, key or locking
  template determines that failure. The Go constructor takes a
  separate branch for 23-byte locking scripts, which we exclude here.
  In particular the theorem covers every P2PKH locking script.

  Checked claims:
  * With either script up to 10,000 bytes and the length restriction
    above, a failed first read reaches all four checked public returns.
  * Both Go error objects hold 27. Both Core status slots hold 15.
  * Each observed decision equals the same per-input Script verdict.
-/

namespace BtcLean.Impl.ISA.Spend.Malformed

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Script
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

/-- Both Go constructors and both Core verifiers return from the same
selected input. The two Core callers use the separate external buffer. -/
def FourObserved (mr mx : Memory) (flags : Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (rv : Btcd.RiscV.State) (x : X86.State)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  Constructors mr mx flags tx i input coin rv x ∧
    RV64.VerifySplitFixture.Full.Outcome flags tx i input coin rc ∧
    X86.Verify.SequencePool.Full.Outcome flags tx i input coin xc

variable {mr mx : Memory} {flags : Flags} {tx : Tx} {block : BtcLean.Block}
  {coins : List Coin} {i : Nat} {input : TxIn} {coin : Coin} {hash tail : List UInt8}
  {op : UInt8} {rv rc : Btcd.RiscV.State} {x xc : X86.State}

/-- The saved links, nil engines, non-nil errors, return registers and
four status reads all come from the same four terminal states. -/
theorem FourObserved.readbacks (run : FourObserved mr mx flags tx i input coin rv x rc xc) :
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧
    rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧ rv.regs 11 ≠ 0 ∧ x.regs 3 ≠ 0 ∧
    rv.regs 12 ≠ 0 ∧ x.regs 1 ≠ 0 ∧
    readLE rv.mem (rv.regs 12) 8 = 27 ∧ readLE x.mem (x.regs 1) 8 = 27 ∧
    rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧ (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
    (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15 := by
  obtain ⟨go, r, a⟩ := run
  obtain ⟨rpc, xpc, re, xe, ri, xi, rd, xd, rcode, xcode⟩ := go.readbacks
  obtain ⟨_, _, _, _, _, _, rpc', _, rz, rstatus, _⟩ := r
  obtain ⟨_, _, _, _, _, xpc', _, _, xz, xstatus⟩ := a
  exact ⟨rpc, xpc, rpc', xpc', re, xe, ri, xi, rd, xd, rcode, xcode, rz, xz,
    rstatus (by decide : (0x4000 : BitVec 64) ≠ 0), xstatus⟩

/-- A failed first token read forces four checked rejections under any
flags and witness. Both scripts may use the full consensus size bound,
with a locking length different from 23. -/
theorem agree_four_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 10000) (bad : Token.read op tail = none)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (plain : coin.output.scriptPubKey.code.val.length ≠ 23) :
    let ok := scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      FourObserved mr mx flags tx i input coin rv x rc xc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  have malformed : ¬Parses input.scriptSig.code.val := by
    rw [sig, parses_cons]
    rintro ⟨token, rest, first, _⟩
    rw [bad] at first
    contradiction
  have limits := TxLimits.of_weight weight member
  obtain ⟨no, rv, x, go, rok, xok⟩ :=
    both_of_weight mr mx flags weight member order selected spent malformed short small plain
  obtain ⟨rc, r, _, _, _, rstatus, rbit⟩ := RV64.VerifySplitFixture.Full.truncated flags
    limits order selected spent sig short bad small
  obtain ⟨xc, a⟩ := X86.Verify.SequencePool.Full.truncated flags limits selected sig short bad small
  refine ⟨no, rv, x, rc, xc, ⟨go, r, a⟩, rok, xok, rbit, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, xz, xstatus⟩ := a
  rw [xz, rstatus, xstatus, no]
  decide

/-- Every P2PKH output with a 20-byte commitment admits the four
rejection paths for a truncated first push through 10,000 bytes. -/
theorem agree_keyHash_four_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 10000) (bad : Token.read op tail = none)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let ok := scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      FourObserved mr mx flags tx i input coin rv x rc xc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  have width : coin.output.scriptPubKey.code.val.length = 25 := by rw [pk, keyHashLength size]
  exact agree_four_of_weight mr mx flags weight member order selected spent sig short bad
    (by omega) (by omega)

end BtcLean.Impl.ISA.Spend.Malformed
