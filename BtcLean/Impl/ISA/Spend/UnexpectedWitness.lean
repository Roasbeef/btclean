import BtcLean.Impl.ISA.RV64.EngineWitnessBothUnexpected
import BtcLean.Impl.ISA.X86.EngineWitnessBothUnexpected
import BtcLean.Impl.ISA.Spend.SequenceWitnessBound
import BtcLean.Impl.ISA.Spend.KeyHashFlags

/-!
  # Two btcd rejections before Execute

  An input outside both program templates cannot use a nonempty
  witness when witness verification is enabled. The independent
  Script rule and the concrete constructor can reject at different
  points.

  Checked claims:
  * A nonempty unexpected witness prevents Script success.
  * Both returned interfaces carry error 63 and bypass Execute.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory Word)
open Tokenizer (word)
open RV64.EngineWitness (Segment old live)
open TokenizerImages

variable {tx : Tx} {i : Nat} {coins : List Coin} {input : TxIn} {coin : Coin}
  {b : BtcLean.Block} {flags : Flags} {pk sig : List UInt8} {count n : Nat}
  {mr mx : Memory} {rv : Btcd.RiscV.State} {x : X86.State}

set_option maxRecDepth 65536

/-- A nonempty witness outside both program templates rules out
success. Any earlier failure of the legacy scripts also rejects. -/
theorem scriptCheck_ordinary_unexpected (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (ordinary : isPayToScriptHash coin.output.scriptPubKey.code.val = false)
    (absent : witnessProgram? coin.output.scriptPubKey.code.val = none)
    (on : flags.witness = true) (unexpected : tx.inputWitness i ≠ []) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent]
  unfold verifyScript
  cases verifyLegacyStacks flags (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩
    none none) input.scriptSig.code.val coin.output.scriptPubKey.code.val <;>
    simp [ordinary, absent, on, unexpected, bind, Except.bind, spendVerdict]

namespace UnexpectedWitness

/-- Both initial memories carry the same scripts, selected index and count.
The two paths retain the states reached by the final checked returns. -/
def Returned (mr mx : Memory) (flags : Flags) (i count n : Nat) (sig pk : List UInt8)
    (rv : Btcd.RiscV.State) (x : X86.State) : Prop :=
  let r := RV64.EngineWitness.WithWitness.registers flags i pk
  let g := X86.EngineWitness.WithWitness.registers flags i pk
  WitnessCaller mr i count n sig pk RV64.EngineWitness.SequenceWit.images ∧
  WitnessCaller mx i count n sig pk X86.EngineWitness.SequenceWit.images ∧
  RV64.EngineWitness.WithWitness.Rejected mr flags i pk rv ∧
  X86.EngineWitness.WithWitness.Rejected mx flags i n sig pk x ∧
  RV64.NewEngine.Unexpected live mr old r rv ∧
  X86.NewEngine.WitnessRejected live mx g old 0 x ∧ rv.pc = 0x5000 ∧ x.pc = 0x5000

/-- The returned error interfaces refer to the copied Go error 63.
The two engines are nil and neither Execute continuation runs. -/
theorem Returned.observed (run : Returned mr mx flags i count n sig pk rv x) :
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧
    rv.regs 11 = btcdRV64ErrorITabBase ∧ x.regs 3 = btcdAMD64ErrorITabBase ∧
    ErrorAt rv.mem (rv.regs 12) 63 0x5aa906 40 ∧ ErrorAt x.mem (x.regs 1) 63 0xad21c8 40 ∧
    ∀ runR runX : Word → Bool,
      (if rv.regs 11 = 0 then runR (rv.regs 10) else false) = false ∧
      (if x.regs 3 = 0 then runX (x.regs 0) else false) = false := by
  obtain ⟨_, _, _, _, ⟨_, _, _, nilR, tabR, _, _, _, errR, _⟩,
    ⟨_, _, _, _, _, _, _, nilX, tabX, _, _, _, errX, _, noX⟩, pc, back⟩ := run
  refine ⟨pc, back, nilR, nilX, tabR, tabX, errR, errX, fun runR runX => ⟨?_, noX runX⟩⟩
  rw [tabR, ite_eq_right (by decide)]

end UnexpectedWitness

end BtcLean.Impl.ISA.Spend
