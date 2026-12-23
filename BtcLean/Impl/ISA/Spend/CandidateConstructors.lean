import BtcLean.Impl.ISA.RV64.EngineCandidateOutside
import BtcLean.Impl.ISA.RV64.EngineCandidatePath
import BtcLean.Impl.ISA.X86.EngineCandidateOutside
import BtcLean.Impl.ISA.X86.EngineCandidatePath
import BtcLean.Impl.ISA.Spend.CandidateMemory

/-!
  # The public btcd errors before script execution

  Both callers load the push-only scanner, parser and error helpers at
  their linked addresses. The flag and the actual locking bytes determine
  whether the scanner can reject scriptSig before the ordinary parser.

  Checked claims:
  * An active P2SH spend with a non-push-only scriptSig returns error 48.
  * A malformed scriptSig causes a checked error for every bounded
    scriptPubKey. Error 48 takes precedence over parser error 27 exactly
    when the P2SH template check is active.
-/

namespace BtcLean.Impl.ISA.Spend.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Script

set_option maxRecDepth 65536

/-- The scanner is selected by the BIP16 flag and the spent script. -/
def active (flags : Flags) (pk : List UInt8) : Bool :=
  flags.p2sh && isPayToScriptHash pk

/-- The public error is the push-only error on the active P2SH path
and the parser error on the ordinary path. -/
def errorCode (flags : Flags) (pk : List UInt8) : Word :=
  if active flags pk then 48 else 27

/-- The two installed callers return from their respective linked
constructors, using the same selected input, witness and spent output. -/
def Constructors (mr mx : Memory) (flags : Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (rv : Btcd.RiscV.State) (x : X86.State) : Prop :=
  let count := tx.body.inputs.val.length
  let n := (tx.inputWitness i).length
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := RV64.EngineWitness.Candidate.memory mr i count n sig pk
  let a := X86.EngineWitness.Candidate.memory mx i count n sig pk
  WitnessCaller r i count n sig pk RV64.EngineWitness.Candidate.images ∧
    WitnessCaller a i count n sig pk X86.EngineWitness.Candidate.images ∧
    if active flags pk then
      RV64.EngineWitness.Candidate.Path r flags i sig pk rv ∧
      X86.EngineWitness.Candidate.Path a flags i sig pk x
    else
      RV64.EngineWitness.Malformed.Path r flags i sig pk rv ∧
      X86.EngineWitness.Malformed.Path a flags i sig pk x

variable {mr mx : Memory} {flags : Flags} {tx : Tx} {i : Nat}
  {block : BtcLean.Block} {coins : List Coin} {input : TxIn} {coin : Coin}
  {rv : Btcd.RiscV.State} {x : X86.State}

/-- Both constructors return nil engines and non-nil error interfaces.
The first words of both returned objects hold the same error code. -/
theorem Constructors.readbacks (h : Constructors mr mx flags tx i input coin rv x) :
    let code := errorCode flags coin.output.scriptPubKey.code.val
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧
    rv.regs 11 ≠ 0 ∧ x.regs 3 ≠ 0 ∧ rv.regs 12 ≠ 0 ∧ x.regs 1 ≠ 0 ∧
    readLE rv.mem (rv.regs 12) 8 = code ∧ readLE x.mem (x.regs 1) 8 = code := by
  obtain ⟨_, _, paths⟩ := h
  unfold errorCode
  split at paths <;> rename_i branch
  · rw [ite_eq_left branch]
    obtain ⟨rpc, re, ri, rd, rc⟩ := paths.1.readback
    obtain ⟨xpc, xe, xi, xd, xc⟩ := paths.2.readback
    exact ⟨rpc, xpc, re, xe, ri, xi, rd, xd, rc, xc⟩
  · rw [ite_eq_right branch]
    obtain ⟨rpc, re, ri, rd, rc⟩ := paths.1.readback
    obtain ⟨xpc, xe, xi, xd, xc⟩ := paths.2.readback
    exact ⟨rpc, xpc, re, xe, ri, xi, rd, xd, rc, xc⟩

/-- Both constructors reject a non-push-only unlocking script when
the selected spent output is a matching, active P2SH script. -/
theorem both_notPushOnly_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (short : input.scriptSig.code.val.length ≤ 10000) (enabled : flags.p2sh = true)
    (hash : isPayToScriptHash coin.output.scriptPubKey.code.val = true)
    (bad : isPushOnly input.scriptSig.code.val = false) :
    scriptCheck flags coins i tx = false ∧
    ∃ rv x, Constructors mr mx flags tx i input coin rv x ∧
      (rv.regs 11 == 0) = scriptCheck flags coins i tx ∧
      (x.regs 3 == 0) = scriptCheck flags coins i tx := by
  obtain ⟨no, r, rv, rp, rc⟩ := RV64.EngineWitness.Candidate.reject_of_weight mr flags
    weight member order selected spent short enabled hash bad
  obtain ⟨_, a, x, xp, xc⟩ := X86.EngineWitness.Candidate.reject_of_weight mx flags
    weight member order selected spent short enabled hash bad
  refine ⟨no, rv, x, ⟨r, a, ?_⟩, rc, xc⟩
  rw [ite_eq_left (show active flags coin.output.scriptPubKey.code.val = true by
    rw [active, enabled, hash]; rfl)]
  exact ⟨rp, xp⟩

/-- With both scripts inside the size limit, any incomplete scriptSig
produces the two public errors, including for a 23-byte locking script. -/
theorem both_malformed_of_weight (mr mx : Memory) (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (bad : ¬Parses input.scriptSig.code.val)
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    scriptCheck flags coins i tx = false ∧
    ∃ rv x, Constructors mr mx flags tx i input coin rv x ∧
      (rv.regs 11 == 0) = scriptCheck flags coins i tx ∧
      (x.regs 3 == 0) = scriptCheck flags coins i tx := by
  by_cases on : active flags coin.output.scriptPubKey.code.val = true
  · obtain ⟨enabled, hash⟩ := Bool.and_eq_true_iff.mp on
    exact both_notPushOnly_of_weight mr mx flags weight member order selected spent short
      enabled hash (notPushOnly_of_malformed bad)
  have skip : flags.p2sh = true → isPayToScriptHash coin.output.scriptPubKey.code.val = false :=
    fun enabled => Bool.eq_false_iff.mpr fun hash => on (Bool.and_eq_true_iff.mpr ⟨enabled, hash⟩)
  have valid := List.getElem?_eq_some_iff.mp selected |>.choose
  have fit : tx.body.inputs.val.length ≤ 2 ^ 21 :=
    le_trans (TxLimits.of_weight weight member).inputs (by decide)
  let n := (tx.inputWitness i).length
  let count := tx.body.inputs.val.length
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := RV64.EngineWitness.Candidate.memory mr i count n sig pk
  let a := X86.EngineWitness.Candidate.memory mx i count n sig pk
  have gr := RV64.EngineWitness.Malformed.rejectOutside_of_weight r flags
    weight member order selected spent bad short small skip
  have gx := X86.EngineWitness.Malformed.rejectOutside_of_weight a flags
    weight member order selected spent bad short small skip
  dsimp only at gr gx
  have rr : RV64.EngineWitness.Malformed.memory r i count n sig pk = r :=
    WitnessCaller.reloadRV64 mr valid fit short small n
  have rx : X86.EngineWitness.Malformed.memory a i count n sig pk = a :=
    WitnessCaller.reloadX86 mx valid fit short small n
  rw [rr] at gr
  rw [rx] at gx
  obtain ⟨no, _, rv, rp, rc⟩ := gr
  obtain ⟨_, _, x, xp, xc⟩ := gx
  refine ⟨no, rv, x, ⟨RV64.EngineWitness.Candidate.installed mr valid fit short small n,
    X86.EngineWitness.Candidate.installed mx valid fit short small n, ?_⟩, rc, xc⟩
  rw [ite_eq_right on]
  exact ⟨rp, xp⟩

end BtcLean.Impl.ISA.Spend.Candidate
