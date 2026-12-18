import BtcLean.Impl.ISA.Spend.UnexpectedWitness
import BtcLean.Impl.ISA.Spend.SequenceBound

/-!
  # Two real constructor returns on an unexpected witness

  Any bounded scripts that fully parse can use this rejection path
  when the nonempty locking script matches neither template. Block
  weight supplies both the input and witness count bounds.

  Checked claims:
  * Both constructors bypass Execute and return the Script verdict.
-/

namespace BtcLean.Impl.ISA.Spend.UnexpectedWitness

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory Word)
open Tokenizer (word)
open RV64.EngineWitness (Segment old live)
open TokenizerImages

variable {tx : Tx} {i : Nat} {coins : List Coin} {input : TxIn} {coin : Coin}
  {b : BtcLean.Block} {flags : Flags} {pk sig hash : List UInt8} {count n : Nat}
  {mr mx : Memory} {rv : Btcd.RiscV.State} {x : X86.State}

set_option maxRecDepth 65536

/-- The two argument registers contain the same Go flag word. -/
theorem argument (flags : Flags) (i : Nat) (pk : List UInt8) :
    RV64.EngineWitness.WithWitness.registers flags i pk 15 = btcdFlagArgument flags ∧
    X86.EngineWitness.WithWitness.registers flags i pk 8 = btcdFlagArgument flags :=
  ⟨rfl, rfl⟩

/-- Both callers with the observed fields and any remaining bytes
reject a positive witness count on these complete scripts. -/
theorem reject (r : WitnessCaller mr i count n sig pk RV64.EngineWitness.SequenceWit.images)
    (g : WitnessCaller mx i count n sig pk X86.EngineWitness.SequenceWit.images)
    (valid : i < count) (fit : count ≤ 2 ^ 21) (fits : n < 2 ^ 63) (present : 0 < n)
    (first : Parses sig) (second : Parses pk) (sigOk : sig.length ≤ 10000)
    (pkOk : pk.length ≤ 10000) (nonempty : pk ≠ [])
    (ordinary : isPayToScriptHash pk = false) (absent : witnessProgram? pk = none)
    (on : flags.witness = true) (p2sh : flags.p2sh = true) :
    ∃ rv x, Returned mr mx flags i count n sig pk rv x := by
  have nonzero : word pk.length ≠ 0 := by
    have pos := List.length_pos_of_ne_nil nonempty
    intro zero
    have eq := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
    change pk.length = 0 at eq
    omega
  obtain ⟨rv, pathR, resultR, backR⟩ := RV64.EngineWitness.WithWitness.reject r valid fit fits
    present first second sigOk pkOk nonzero ordinary absent on p2sh
  obtain ⟨x, pathX, resultX, backX⟩ := X86.EngineWitness.WithWitness.reject g valid fit fits
    present first second sigOk pkOk nonzero ordinary absent on p2sh
  exact ⟨rv, x, r, g, pathR, pathX, resultR, resultX, backR, backX⟩

/-- The two measured constructor returns report the Script result
for the same selected input. Both expose the copied error code. -/
def Agreement (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop :=
  let pk := coin.output.scriptPubKey.code.val
  let ok := scriptCheck flags coins i tx
  ok = false ∧
  RV64.EngineWitness.WithWitness.registers flags i pk 15 = btcdFlagArgument flags ∧
  X86.EngineWitness.WithWitness.registers flags i pk 8 = btcdFlagArgument flags ∧
  ∃ mr mx rv x, Returned mr mx flags i tx.body.inputs.val.length (tx.inputWitness i).length
    input.scriptSig.code.val pk rv x ∧
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧
    rv.regs 11 = btcdRV64ErrorITabBase ∧ x.regs 3 = btcdAMD64ErrorITabBase ∧
    ErrorAt rv.mem (rv.regs 12) 63 0x5aa906 40 ∧ ErrorAt x.mem (x.regs 1) 63 0xad21c8 40 ∧
    ∀ runR runX : Word → Bool,
      (if rv.regs 11 = 0 then runR (rv.regs 10) else false) = ok ∧
      (if x.regs 3 = 0 then runX (x.regs 0) else false) = ok

/-- On a weight-bounded transaction with a nonempty unexpected
witness, both btcd targets return the same false Script verdict
for any two complete bounded scripts outside the two templates. -/
theorem agree_of_weight
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (first : Parses input.scriptSig.code.val) (second : Parses coin.output.scriptPubKey.code.val)
    (sigOk : input.scriptSig.code.val.length ≤ 10000)
    (pkOk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (nonempty : coin.output.scriptPubKey.code.val ≠ [])
    (ordinary : isPayToScriptHash coin.output.scriptPubKey.code.val = false)
    (absent : witnessProgram? coin.output.scriptPubKey.code.val = none)
    (on : flags.witness = true) (p2sh : flags.p2sh = true)
    (unexpected : tx.inputWitness i ≠ []) : Agreement flags coins i tx input coin := by
  have no := scriptCheck_ordinary_unexpected flags ordered selected spent ordinary absent
    on unexpected
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := SequenceFixture.count_of_weight weight member
  have fits := SequenceWitnessFields.count_of_weight weight member i
  have create := fun images (code : Segment.ordered 0xf000
      (images ++ [.field 0x1000000 0x4000]) = true) =>
    WitnessCaller.place valid fit sigOk pkOk code (tx.inputWitness i).length
      (TxFixture.fallback tx.body i input)
  obtain ⟨rv, x, run⟩ := reject (create RV64.EngineWitness.SequenceWit.images (by decide +kernel))
    (create X86.EngineWitness.SequenceWit.images (by decide +kernel)) valid fit fits
    (List.length_pos_of_ne_nil unexpected) first second sigOk pkOk nonempty ordinary absent on p2sh
  have bits := argument flags i coin.output.scriptPubKey.code.val
  refine ⟨no, bits.1, bits.2, _, _, rv, x, run, ?_⟩
  rw [no]
  exact run.observed

end BtcLean.Impl.ISA.Spend.UnexpectedWitness
