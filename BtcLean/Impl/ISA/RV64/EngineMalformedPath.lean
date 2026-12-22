import BtcLean.Impl.ISA.RV64.EngineMalformedReturn
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # Observing the btcd RV64 malformed script return

  Expose the same final state as the checked RET. The description
  comes from the actual concatenation call and the code is read
  through the data word of the returned interface.

  Checked claims:
  * The returned engine is nil and the interface points to code 27.
  * Any selected malformed unlocking script within the caller bounds
    reaches that state for every initial memory and consensus flag set.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Malformed

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State)
open Spend Spend.Malformed NewEngine WithWitness
open Tokenizer TokenizerImages

set_option maxRecDepth 65536

/-- The public return restores the caller and supplies the error
interface with a nil engine and the concatenated description. -/
def Observed (out : State) (msg : List (BitVec 8)) : Prop :=
  out.pc = 0x5000 ∧ out.regs 2 = old + 200 ∧ out.regs 27 = 0x6000 ∧
  out.regs 10 = 0 ∧ out.regs 11 = btcdRV64ErrorITabBase ∧ out.regs 11 ≠ 0 ∧
  PackedError protect permissions.readable out.mem (out.regs 12) msg

/-- The checked execution visits the two typed allocation sites, the
failed read and the two mapped error functions before returning. -/
def Path (m : Memory) (flags : Script.Flags) (i : Nat) (sig pk : List UInt8)
    (out : State) : Prop :=
  ∃ (vm pair : Word) (j : Nat) (_hj : j < sig.length)
      (why : PushFailure) (active s u : State),
    Script.Token.read sig[j] (sig.drop (j + 1)) = none ∧
    ViaPair permissions live reply old vm pair (registers flags i pk) m active ∧
    FailedAt active.mem 0xc000 sig[j] j sig.length why ∧ CheckedTrace permissions active s ∧
    Next.ConcatArgs s.mem (Next.frame (child old)) 0x6000 sig[j] why s.regs ∧
    Next.ViaError permissions reply why s u ∧ Returns permissions u (· = out) ∧
    Observed out (message s.mem (Next.strings s.regs))

variable {tx : Tx} {coins : List Coin} {i : Nat} {input : TxIn} {coin : Coin}
  {block : BtcLean.Block} {flags : Script.Flags} {m : Memory} {sig pk : List UInt8} {out : State}

/-- The public error is non-nil, its data points to code 27 and the
engine result is zero. The caller resumes at its saved link. -/
theorem Path.readback (h : Path m flags i sig pk out) :
    out.pc = 0x5000 ∧ out.regs 10 = 0 ∧ out.regs 11 ≠ 0 ∧
    out.regs 12 ≠ 0 ∧ readLE out.mem (out.regs 12) 8 = 27 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pc,
    _, _, engine, _, table, _, _, storage, _, value, _⟩ := h
  exact ⟨pc, engine, table, storage.1, value.1⟩

/-- For any selected input of a transaction in a block within the
weight limit, a malformed unlocking script causes a checked return
with error 27. Both scripts fit the caller and the locking length
is different from the length of a P2SH script. -/
theorem reject_of_weight (raw : Memory) (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (bad : ¬Parses input.scriptSig.code.val)
    (sigOk : input.scriptSig.code.val.length ≤ 10000)
    (pkOk : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (plain : coin.output.scriptPubKey.code.val.length ≠ 23) :
    let n := (tx.inputWitness i).length
    let u := input.scriptSig.code.val
    let v := coin.output.scriptPubKey.code.val
    let start := memory raw i tx.body.inputs.val.length n u v
    Script.scriptCheck flags coins i tx = false ∧
      WitnessCaller start i tx.body.inputs.val.length n u v images ∧
      ∃ t, Path start flags i u v t ∧ (t.regs 11 == 0) = Script.scriptCheck flags coins i tx := by
  have valid := List.getElem?_eq_some_iff.mp selected |>.choose
  have fit : tx.body.inputs.val.length ≤ 2 ^ 21 :=
    le_trans (TxLimits.of_weight weight member).inputs (by decide)
  have short : word coin.output.scriptPubKey.code.val.length ≠ 23 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at len
    exact plain len
  have caller := installed raw valid fit sigOk pkOk (tx.inputWitness i).length
  have verdict := scriptCheck_parseFailure flags order selected spent (.inl bad)
  obtain ⟨vm, pair, j, hj, why, active, s, u, failed, path, reason, reached,
    args, via, before, t, trace, ret, step, pc, top, thread,
    engine, table, ne, packed, _⟩ :=
    reject flags order selected spent fit bad sigOk pkOk short caller
  refine ⟨verdict, caller, t, ?_, by rw [verdict]; exact beq_eq_false_iff_ne.mpr ne⟩
  exact ⟨vm, pair, j, hj, why, active, s, u, failed, path, reason, reached,
    args, via, ⟨before, t, trace, ret, step, rfl⟩, pc, top, thread,
    engine, table, ne, packed⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.Malformed
