import BtcLean.Impl.ISA.X86.VerifySavedPairReached
import BtcLean.Impl.ISA.Spend.KeyHashFlagMismatchObserved

/-!
  # Four public returns on a wrong P2PKH key hash

  NewEngine and Execute return different Go error interfaces. Both Core
  targets return a Boolean and write an error code. Read each result
  from its own caller after the checked return.

  Checked claims:
  * The four callers have concrete return states on both witness branches.
  * The Go errors and the two zero returns agree with Script.
  * Both Core callers read error 11 and recover their saved registers.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

open BtcLean.Impl.Btcd.RiscV (readLE)
open RV64.VerifySplitFixture.Flagged (ReturnedMismatch)
open X86.Verify.SequencePool.KeyHash (flagMemory flagRegisters)
open X86.Verify.SequencePool.KeyHash.Backup (LoadedPair ReachedComparison MismatchReturn)

/-- These public states belong to the selected Go error paths and the
two Core comparisons reached from the supplied scripts. Both Core
executions return zero with error 11. -/
structure MismatchObserved (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (ok : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- Both Go interfaces report the verdict at the selected return site. -/
  engines : GoMismatchAt flags tx i input coin hash signature key rv x ok
  /-- The RV64 comparison leads to the reader release and a public return. -/
  rvReturn : ReturnedMismatch flags tx i input coin hash signature key rc
  /-- The x86-64 loader and reached comparison lead to the same public rejection. -/
  xReturn :
    let raw := Core.Legacy.image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧
    ∃ ptr address s target u,
      ReachedComparison flags (flagMemory raw empty sig pk) sig hash signature.data key.data
        ptr address s target u ∧
      MismatchReturn flags hash signature.data key.data ptr address s target u xc ok
  /-- The four return PCs name the original public callers. -/
  pc : rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000
  /-- The Core callee-saved registers and x86-64 TLS base survive. -/
  restored : RV64.GetOp.Restored (RV64.VerifySplitFixture.Flagged.registers flags) rc.regs ∧
    xc.fsBase = 0x6000 ∧ X86.GetOp.Restored (flagRegisters flags) xc.regs
  /-- Both Core result registers contain zero and report the given verdict. -/
  values : rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧ (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok
  /-- Both Core status slots contain the EQUALVERIFY error. -/
  status : (readLE rc.mem 0x4000 4).truncate 32 = 11 ∧
    (readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 = 11

/-- Each universal mismatch agreement admits four actual return states
with the error tests and result registers tied to the Script verdict. -/
theorem FourMismatch.witness
    (runs : FourMismatch flags coins i tx input coin hash signature key) :
    ∃ rv x rc xc, MismatchObserved flags tx i input coin hash signature key
      (scriptCheck flags coins i tx) rv x rc xc := by
  obtain ⟨rv, x, engines, prv, px⟩ := runs.goReturns
  obtain ⟨no, _, rvPath, loaded, xPath⟩ := runs
  rw [no] at rvPath xPath engines ⊢
  obtain ⟨rc, path, prc, rs, r0, re⟩ := rvPath.witness
  obtain ⟨p, a, t, target, w, xc, reached, result, pxc, tls, xs, x0, xe⟩ := xPath.reached
  refine ⟨rv, x, rc, xc, engines, path, ⟨loaded, p, a, t, target, w, reached, result⟩,
    ⟨prv, px, prc, pxc⟩, ⟨rs, tls, xs⟩, ⟨r0, x0, ?_⟩, re, xe⟩
  rw [r0, x0]
  decide

/-- For two pushes and a wrong key hash in a weight-bounded block,
the four universal rejection paths and a concrete set of return states
all agree with Script, including the unexpected witness case. -/
theorem agree_mismatch_four_of_weight (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash)
    (combo : flags.witness = true → flags.p2sh = true) :
    scriptCheck flags coins i tx = false ∧
    FourMismatch flags coins i tx input coin hash signature key ∧
    ∃ rv x rc xc, MismatchObserved flags tx i input coin hash signature key
      (scriptCheck flags coins i tx) rv x rc xc := by
  have runs :=
    reject_four_of_weight weight member ordered selected spent seq pk size different combo
  exact ⟨runs.1, runs, runs.witness⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
