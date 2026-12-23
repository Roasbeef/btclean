import BtcLean.Impl.ISA.X86.EngineCandidateReturn
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # The x86-64 push-only error at the public return

  The caller receives the constructor's error even if the scanner
  first used the ordinary tokenizer error helpers. The postcondition
  retains the result of the conversion and the checked return step.

  Checked claims:
  * A matching P2SH output with a non-push-only input returns a nil
    engine and an error whose data starts with 48.
  * The public error test agrees with scriptCheck for the selected input.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Spend NewEngine WithWitness
open Tokenizer (word)
open RV64.EngineWitness (old live)

set_option maxRecDepth 65536

/-- The installed constructor reaches the push-only scanner, boxes its
own error, then returns to the caller with the frame restored. -/
def Path (m : Memory) (flags : Script.Flags) (i : Nat) (sig pk : List UInt8)
    (out : State) : Prop :=
  let r := registers flags i pk
  out.pc = 0x5000 ∧
  ∃ vm s t u, ViaPushEntry permissions live reply old 0 vm m r
      .unknown 0xc000 (word sig.length) (word sig.length) s ∧
    ViaPush permissions reply (Scan.frame old) 0xc000 sig s t ∧ Declined live m old 0 r t ∧
    ViaPushBox permissions reply old t u ∧ Returns permissions u (· = out) ∧
    PushRejected live m r old 0 false out

variable {tx : Tx} {coins : List Coin} {i : Nat} {input : TxIn} {coin : Coin}
  {block : BtcLean.Block} {flags : Script.Flags} {m : Memory} {sig pk : List UInt8} {out : State}

/-- The nil engine and non-nil interface point the caller to the
boxed push-only error with code 48. -/
theorem Path.readback (h : Path m flags i sig pk out) :
    out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ out.regs 3 ≠ 0 ∧
    out.regs 1 ≠ 0 ∧ readLE out.mem (out.regs 1) 8 = 48 := by
  obtain ⟨pc, _, _, _, _, _, _, _, _, _, link, _, _, _, _, _, _,
    engine, table, value, _, _, code, _⟩ := h
  exact ⟨pc, engine, by rw [table]; decide, value, code.1⟩

/-- A selected non-push-only scriptSig with a matching P2SH output
reaches the checked public error in a block within the weight limit. -/
theorem reject_of_weight (raw : Memory) (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (short : input.scriptSig.code.val.length ≤ 10000) (enabled : flags.p2sh = true)
    (hash : Script.isPayToScriptHash coin.output.scriptPubKey.code.val = true)
    (bad : Script.isPushOnly input.scriptSig.code.val = false) :
    let n := (tx.inputWitness i).length
    let u := input.scriptSig.code.val
    let v := coin.output.scriptPubKey.code.val
    let start := memory raw i tx.body.inputs.val.length n u v
    Script.scriptCheck flags coins i tx = false ∧
      WitnessCaller start i tx.body.inputs.val.length n u v images ∧
      ∃ t, Path start flags i u v t ∧ (t.regs 3 == 0) = Script.scriptCheck flags coins i tx := by
  have valid := List.getElem?_eq_some_iff.mp selected |>.choose
  have fit : tx.body.inputs.val.length ≤ 2 ^ 21 :=
    le_trans (TxLimits.of_weight weight member).inputs (by decide)
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
    rw [hash.1.1.1]
    decide
  have caller := installed raw valid fit short small (tx.inputWitness i).length
  have no := scriptCheck_notPushOnly order selected spent enabled hash bad
  have rejected := reject flags order selected spent fit short enabled hash bad caller
  rw [no] at rejected
  obtain ⟨vm, s, t, u, entry, scan, declined, boxed, before, out, trace, ret, step, result⟩ :=
    rejected
  have link := caller.1.readField (i := 7) (base := 0x8000) (value := 0x5000) rfl
  have run : Path _ flags i input.scriptSig.code.val coin.output.scriptPubKey.code.val out :=
    ⟨result.1.trans link, vm, s, t, u, entry, scan, declined, boxed,
      ⟨before, out, trace, ret, step, rfl⟩, result⟩
  exact ⟨no, caller, out, run, by rw [no]; exact beq_eq_false_iff_ne.mpr run.readback.2.2.1⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Candidate
