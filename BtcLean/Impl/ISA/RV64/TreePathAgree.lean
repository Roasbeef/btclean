import BtcLean.Impl.ISA.RV64.TapExecute
import BtcLean.Impl.ISA.RV64.TreePathTurn
import BtcLean.Impl.ISA.Spend.TaprootScriptRule

/-!
  # The Taproot script path on btcd for RV64, up to the run of the script

  Checked claims:
  * On the engine for a Taproot output, Execute agrees with the Script rule for
    every script path that the rule decides before it runs the script. These are
    all wrong control blocks and commitments, all leaf versions other than 0xc0,
    all tapscripts with an OP_SUCCESS opcode and all that do not parse.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (tapExecute)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.SpendImages

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {old g vm pair main ra data cap wit : Word} {depth below e fee most more i : Nat} {t : State}
  {witness inputs : List (List UInt8)} {key control script : List UInt8} {ok : Bool}
  {flags : Script.Flags} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}

/-- Execute agrees with the Script rule. -/
theorem agree_executeEarly
    (h : TreeOpened p lib H I m old g vm pair main data cap wit depth below e fee most more i
      witness inputs key control script)
    (early : earlyVerdict key control script = some ok)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness)
    (segwit : flags.witness = true) (taproot : flags.taproot = true)
    (even : ra &&& ~~~1 = ra)
    (space : H.charge 9 + H.charge 24 + treeCost H fee more control ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧
      (u.regs 10 == 0) = Script.scriptCheck flags coins i tx ∧ ∀ x, I x → u.mem x = m x) t := by
  have rule := Spend.scriptCheck_taprootEarly (flags := flags) ordered selected spent left right
    held h.split segwit taproot h.size h.yes early
  refine (tapExecute h.toTapOpened even space h.look pc link top thread ptr mem fun s call =>
    treeCalled h early call).mono fun u done => ?_
  obtain ⟨at_, stack, g', answer, kept⟩ := done
  refine ⟨at_, stack, g', ?_, kept⟩
  rw [rule, Bool.eq_iff_iff, beq_iff_eq, answer]

end BtcLean.Impl.ISA.RV64.WitnessTree
