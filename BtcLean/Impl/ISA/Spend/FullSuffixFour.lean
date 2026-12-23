import BtcLean.Impl.ISA.Spend.MalformedConstructors
import BtcLean.Impl.ISA.RV64.VerifyFullSuffix
import BtcLean.Impl.ISA.X86.VerifySuffixPublic
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # Four public rejections after a nonempty push prefix

  The two Go constructors reject the malformed unlocking script before
  execution. Both Core callers first build the stack of complete pushes,
  then detect the incomplete read and release every owned allocation.
  The separate Go branch for a 23-byte locking script is excluded.

  Checked claims:
  * All four callers and scriptCheck reject the same selected input.
  * Both Go error objects contain 27 and both Core status words contain 15.
  * Every P2PKH locking script satisfies the locking size conditions.
-/

namespace BtcLean.Impl.ISA.Spend.Malformed

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Script
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

/-- Both constructors and both verifiers return from the same selected
input, with the complete unlocking buffer available in each caller. -/
def SuffixObserved (mr mx : Memory) (flags : Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (rv : Btcd.RiscV.State) (x : X86.State)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  Constructors mr mx flags tx i input coin rv x ∧
    RV64.VerifySplitFixture.Full.SuffixOutcome flags tx i input coin rc ∧
    X86.Verify.SequencePool.Full.SuffixOutcome flags tx i input coin xc

variable {mr mx : Memory} {flags : Flags} {tx : Tx} {block : BtcLean.Block}
  {coins : List Coin} {i : Nat} {input : TxIn} {coin : Coin} {hash : List UInt8}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

/-- The four terminal states have the original links, two nil engines,
non-nil error interfaces, false results and the actual four error codes. -/
theorem SuffixObserved.readbacks (run : SuffixObserved mr mx flags tx i input coin rv x rc xc) :
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧
    rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧ rv.regs 11 ≠ 0 ∧ x.regs 3 ≠ 0 ∧
    rv.regs 12 ≠ 0 ∧ x.regs 1 ≠ 0 ∧
    readLE rv.mem (rv.regs 12) 8 = 27 ∧ readLE x.mem (x.regs 1) 8 = 27 ∧
    rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧ (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
    (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15 := by
  obtain ⟨go, r, a⟩ := run
  obtain ⟨rpc, xpc, re, xe, ri, xi, rd, xd, rcode, xcode⟩ := go.readbacks
  obtain ⟨_, _, _, _, _, _, rpc', _, rz, rstatus, _⟩ := r
  obtain ⟨_, _, _, _, xpc', _, _, xz, xstatus⟩ := a
  exact ⟨rpc, xpc, rpc', xpc', re, xe, ri, xi, rd, xd, rcode, xcode, rz, xz,
    rstatus (by decide : (0x4000 : BitVec 64) ≠ 0), xstatus⟩

/-- Every incomplete read after one to 1,000 nonempty data pushes of
at most 520 bytes leads to the same rejection by the four callers and
scriptCheck, for both scripts within 10,000 bytes and locking length
other than 23. All consensus flags and witness projections are allowed. -/
theorem agree_suffix_four_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (pos : 1 ≤ (Token.readAll input.scriptSig.code.val).length)
    (limit : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬Parses input.scriptSig.code.val)
    (plain : coin.output.scriptPubKey.code.val.length ≠ 23) :
    let ok := scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      SuffixObserved mr mx flags tx i input coin rv x rc xc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  have limits := TxLimits.of_weight weight member
  obtain ⟨no, rv, x, go, rok, xok⟩ :=
    both_of_weight mr mx flags weight member order selected spent bad short small plain
  obtain ⟨rc, r, _, _, rz, rstatus⟩ :=
    RV64.VerifySplitFixture.Full.suffix flags limits selected short small pos limit bounds bad
  obtain ⟨xc, a⟩ := X86.Verify.SequencePool.Full.suffix flags limits selected
    pos limit bounds bad short small
  refine ⟨no, rv, x, rc, xc, ⟨go, r, a⟩, rok, xok, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, xz, xstatus⟩ := a
  rw [rz, xz, rstatus, xstatus, no]
  decide

/-- Every P2PKH output with a 20-byte commitment has all four observed
rejections under the same unlocking bounds and token conditions. -/
theorem agree_keyHash_suffix_four_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (pos : 1 ≤ (Token.readAll input.scriptSig.code.val).length)
    (limit : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬Parses input.scriptSig.code.val)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let ok := scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      SuffixObserved mr mx flags tx i input coin rv x rc xc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  have width : coin.output.scriptPubKey.code.val.length = 25 := by rw [pk, keyHashLength size]
  exact agree_suffix_four_of_weight mr mx flags weight member order selected spent short
    (by omega) pos limit bounds bad (by omega)

end BtcLean.Impl.ISA.Spend.Malformed
