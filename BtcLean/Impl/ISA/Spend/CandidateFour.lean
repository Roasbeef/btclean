import BtcLean.Impl.ISA.Spend.CandidateConstructors
import BtcLean.Impl.ISA.Spend.FailedSuffix
import BtcLean.Impl.ISA.RV64.VerifyFullTruncated
import BtcLean.Impl.ISA.X86.VerifyFullTruncated
import BtcLean.Impl.ISA.RV64.VerifyFullSuffix
import BtcLean.Impl.ISA.X86.VerifySuffixPublic

/-!
  # Four public rejections for every bounded scriptPubKey

  A failed first read and a failed read after a nonempty push prefix
  leave different stacks for Bitcoin Core to release. Both paths set
  the same error. The btcd constructor can instead report its earlier
  push-only error. All four machine paths use the selected script bytes,
  consensus flags and witness from the same input.

  Checked claims:
  * Both Core returns expose status 15 after zero to 1,000 complete
    nonempty pushes of at most 520 bytes and an incomplete token.
  * For any locking script of at most 10,000 bytes, both btcd errors
    have code 48 for active P2SH and 27 otherwise.
  * Under the script size and block weight bounds the four returned
    decisions all equal scriptCheck, with no locking template exclusion.
-/

namespace BtcLean.Impl.ISA.Spend.Candidate

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Script
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

/-- The two Core verifiers use the first-read return when the prefix
is empty, and the populated stack return for a nonempty prefix. -/
def CorePaths (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  if (Token.readAll input.scriptSig.code.val).isEmpty then
    RV64.VerifySplitFixture.Full.Outcome flags tx i input coin rc ∧
      X86.Verify.SequencePool.Full.Outcome flags tx i input coin xc
  else
    RV64.VerifySplitFixture.Full.SuffixOutcome flags tx i input coin rc ∧
      X86.Verify.SequencePool.Full.SuffixOutcome flags tx i input coin xc

/-- The two constructors and both Core verifiers return for the same
selected input. Each Go caller can start with its own fallback memory. -/
def FourObserved (mr mx : Memory) (flags : Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (rv : Btcd.RiscV.State) (x : X86.State)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  Constructors mr mx flags tx i input coin rv x ∧ CorePaths flags tx i input coin rc xc

variable {mr mx : Memory} {flags : Flags} {tx : Tx} {block : BtcLean.Block}
  {coins : List Coin} {i : Nat} {input : TxIn} {coin : Coin}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

/-- At the two saved caller addresses the return values are false and
both four-byte status slots contain the malformed-token error. -/
theorem CorePaths.readbacks (paths : CorePaths flags tx i input coin rc xc) :
    rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧ rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧
    (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
    (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15 := by
  unfold CorePaths at paths
  split at paths
  · obtain ⟨_, _, _, _, _, _, rpc, _, rz, status, _⟩ := paths.1
    obtain ⟨_, _, _, _, _, xpc, _, _, xz, error⟩ := paths.2
    exact ⟨rpc, xpc, rz, xz, status (by decide : (0x4000 : BitVec 64) ≠ 0), error⟩
  · obtain ⟨_, _, _, _, _, _, rpc, _, rz, status, _⟩ := paths.1
    obtain ⟨_, _, _, _, xpc, _, _, xz, error⟩ := paths.2
    exact ⟨rpc, xpc, rz, xz, status (by decide : (0x4000 : BitVec 64) ≠ 0), error⟩

/-- Every failing token after the stated prefix reaches both Core
returns, including a failure at byte zero. -/
theorem core_of_limits (flags : Flags) (limits : TxLimits tx.body)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (limit : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬Parses input.scriptSig.code.val) :
    ∃ rc xc, CorePaths flags tx i input coin rc xc := by
  by_cases empty : Token.readAll input.scriptSig.code.val = []
  · obtain ⟨op, tail, sig, failed⟩ := (readAll_nil_iff_firstFailure bad).mp empty
    obtain ⟨rc, r, _⟩ := RV64.VerifySplitFixture.Full.truncated flags limits
      order selected spent sig short failed small
    obtain ⟨xc, x⟩ := X86.Verify.SequencePool.Full.truncated flags limits
      selected sig short failed small
    exact ⟨rc, xc, by simpa only [CorePaths, empty, List.isEmpty_nil, ite_true] using And.intro r x⟩
  have pos : 1 ≤ (Token.readAll input.scriptSig.code.val).length :=
    List.length_pos_iff.mpr empty
  obtain ⟨rc, r, _⟩ := RV64.VerifySplitFixture.Full.suffix flags limits selected
    short small pos limit bounds bad
  obtain ⟨xc, x⟩ := X86.Verify.SequencePool.Full.suffix flags limits selected
    pos limit bounds bad short small
  refine ⟨rc, xc, ?_⟩
  rw [CorePaths, ite_eq_right (by simpa using empty)]
  exact ⟨r, x⟩

/-- The same four terminal states supply both error objects, both
status words, all four return PCs and the four result registers. -/
theorem FourObserved.readbacks (run : FourObserved mr mx flags tx i input coin rv x rc xc) :
    let code := errorCode flags coin.output.scriptPubKey.code.val
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧
    rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧ rv.regs 11 ≠ 0 ∧ x.regs 3 ≠ 0 ∧
    rv.regs 12 ≠ 0 ∧ x.regs 1 ≠ 0 ∧
    readLE rv.mem (rv.regs 12) 8 = code ∧ readLE x.mem (x.regs 1) 8 = code ∧
    rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧ (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
    (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15 := by
  obtain ⟨rpc, xpc, re, xe, ri, xi, rd, xd, rcode, xcode⟩ := run.1.readbacks
  obtain ⟨rpc', xpc', rz, xz, rstatus, xstatus⟩ := run.2.readbacks
  exact ⟨rpc, xpc, rpc', xpc', re, xe, ri, xi, rd, xd, rcode, xcode, rz, xz, rstatus, xstatus⟩

/-- Any bounded scriptPubKey, including active P2SH, gives four checked
rejections for a malformed scriptSig after at most 1,000 complete
nonempty data pushes of at most 520 bytes each. -/
theorem agree_four_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (limit : (Token.readAll input.scriptSig.code.val).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll input.scriptSig.code.val,
      0 < t.data.length ∧ t.data.length ≤ 520)
    (bad : ¬Parses input.scriptSig.code.val) :
    let ok := scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      FourObserved mr mx flags tx i input coin rv x rc xc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  obtain ⟨no, rv, x, go, rok, xok⟩ :=
    both_malformed_of_weight mr mx flags weight member order selected spent bad short small
  obtain ⟨rc, xc, core⟩ := core_of_limits flags (TxLimits.of_weight weight member)
    order selected spent short small limit bounds bad
  refine ⟨no, rv, x, rc, xc, ⟨go, core⟩, rok, xok, ?_⟩
  obtain ⟨_, _, rz, xz, rstatus, xstatus⟩ := core.readbacks
  rw [rz, xz, rstatus, xstatus, no]
  decide

end BtcLean.Impl.ISA.Spend.Candidate
