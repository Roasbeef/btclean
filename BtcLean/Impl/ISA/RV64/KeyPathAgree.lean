import BtcLean.Impl.ISA.RV64.KeyPathFinish
import BtcLean.Impl.ISA.Spend.TaprootKeyRule

/-!
  # The Taproot key path on btcd for RV64

  Checked claims:
  * On the engine for a Taproot output, Execute agrees with the Script rule for
    every witness of one item and at most one annex, if the key is true as a
    stack element. This includes every wrong signature and every wrong length.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend (KeyWitness)
open BtcLean.Script.Taproot (annex?)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {old g vm pair main ra data cap wit : Word} {depth below e fee most i : Nat} {t : State}
  {witness : List (List UInt8)} {key sig : List UInt8} {flags : Script.Flags}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}

/-- Execute agrees with the Script rule. -/
theorem agree_executeKey
    (h : KeyOpened p lib H I m old g vm pair main data cap wit depth below e fee most
      ⟨coins.map Coin.output, i, tx⟩ witness key sig)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness) (shape : KeyWitness witness sig)
    (segwit : flags.witness = true) (taproot : flags.taproot = true)
    (even : ra &&& ~~~1 = ra)
    (space : H.charge 9 + H.charge 24 + keyCost H fee (annex? witness) ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧
      (u.regs 10 == 0) = Script.scriptCheck flags coins i tx ∧ ∀ x, I x → u.mem x = m x) t := by
  have rule := Spend.scriptCheck_taprootKey (flags := flags) ordered selected spent left right
    held shape segwit taproot h.size h.yes
  refine (keyExecute h even space pc link top thread ptr mem).mono fun u done => ?_
  obtain ⟨at_, stack, g', answer, kept⟩ := done
  refine ⟨at_, stack, g', ?_, kept⟩
  rw [Bool.eq_iff_iff, rule, beq_iff_eq, answer]
  rfl

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
