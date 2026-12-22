import BtcLean.Impl.ISA.RV64.EngineMalformedPath
import BtcLean.Impl.ISA.X86.EngineMalformedPath

/-!
  # Both btcd constructors return a malformed push error

  One script can have a complete prefix and still fail the next
  read. Use the independent reader on the entire script to select
  this case. Neither the witness nor any signature check is needed.

  Checked claims:
  * Both linked constructors reject every malformed unlocking script
    within the caller bounds when the locking length differs from 23.
  * Both data words identify a readable error containing code 27.
-/

namespace BtcLean.Impl.ISA.Spend.Malformed

open BtcLean.Impl.Btcd.RiscV (Memory readLE)

set_option maxRecDepth 65536

/-- The two Go paths start with the same input, witness count, scripts
and flags. Their other initial memory is independent. -/
def Constructors (mr mx : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (rv : Btcd.RiscV.State) (x : X86.State) : Prop :=
  let count := tx.body.inputs.val.length
  let n := (tx.inputWitness i).length
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := RV64.EngineWitness.Malformed.memory mr i count n sig pk
  let a := X86.EngineWitness.Malformed.memory mx i count n sig pk
  WitnessCaller r i count n sig pk RV64.EngineWitness.Malformed.images ∧
    WitnessCaller a i count n sig pk X86.EngineWitness.Malformed.images ∧
    RV64.EngineWitness.Malformed.Path r flags i sig pk rv ∧
    X86.EngineWitness.Malformed.Path a flags i sig pk x

variable {mr mx : Memory} {flags : Script.Flags} {tx : Tx} {i : Nat}
  {block : BtcLean.Block} {coins : List Coin} {input : TxIn} {coin : Coin}
  {rv : Btcd.RiscV.State} {x : X86.State}

/-- Each constructor returns a nil engine and a non-nil error interface
whose data word points to code 27. Both return to the saved link. -/
theorem Constructors.readbacks (h : Constructors mr mx flags tx i input coin rv x) :
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧
    rv.regs 11 ≠ 0 ∧ x.regs 3 ≠ 0 ∧ rv.regs 12 ≠ 0 ∧ x.regs 1 ≠ 0 ∧
    readLE rv.mem (rv.regs 12) 8 = 27 ∧ readLE x.mem (x.regs 1) 8 = 27 := by
  obtain ⟨_, _, r, a⟩ := h
  obtain ⟨rpc, re, ri, rd, rc⟩ := r.readback
  obtain ⟨xpc, xe, xi, xd, xc⟩ := a.readback
  exact ⟨rpc, xpc, re, xe, ri, xi, rd, xd, rc, xc⟩

/-- Failure to parse any part of the selected scriptSig forces the two
constructor errors and a false Script verdict under every flag set. -/
theorem both_of_weight (mr mx : Memory) (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (bad : ¬Parses input.scriptSig.code.val)
    (sigOk : input.scriptSig.code.val.length ≤ 10000)
    (pkOk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (plain : coin.output.scriptPubKey.code.val.length ≠ 23) :
    Script.scriptCheck flags coins i tx = false ∧
    ∃ rv x, Constructors mr mx flags tx i input coin rv x ∧
      (rv.regs 11 == 0) = Script.scriptCheck flags coins i tx ∧
      (x.regs 3 == 0) = Script.scriptCheck flags coins i tx := by
  obtain ⟨no, r, rv, rp, rc⟩ := RV64.EngineWitness.Malformed.reject_of_weight mr flags
    weight member order selected spent bad sigOk pkOk plain
  obtain ⟨_, a, x, xp, xc⟩ := X86.EngineWitness.Malformed.reject_of_weight mx flags
    weight member order selected spent bad sigOk pkOk plain
  exact ⟨no, rv, x, ⟨r, a, rp, xp⟩, rc, xc⟩

end BtcLean.Impl.ISA.Spend.Malformed
