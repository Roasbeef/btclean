import BtcLean.Impl.ISA.RV64.ProgramExecute
import BtcLean.Impl.ISA.Spend.WitnessKeyHashRule

/-!
  # P2WPKH on btcd for RV64

  Checked claims:
  * On the engine for a version-zero program of 20 bytes, Execute agrees with
    the Script rule for every witness of two items with at most 520 bytes each,
    if the program is true as a stack element. This includes every wrong key and
    every wrong signature.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.ScriptHash (Services)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {I : Word → Prop}
  {m : Memory} {old g vm pair main ra data cap prog room wit wcap txs sigPtr keyPtr : Word}
  {digest sig key : List UInt8} {flags : Script.Flags} {t : State} {i : Nat} {coins : List Coin}
  {tx : Tx} {input : TxIn} {coin : Coin} {depth e fee e' fee' k v sigCap keyCap : Nat}

/-- Execute agrees with the Script rule. -/
theorem agree_executeProgram (services : Services p lib H S V E e fee e' fee' k)
    (concats : Concats p lib H)
    (h : ProgramOpened p lib H I S V E m old g vm pair main data cap prog room wit wcap txs depth
      e e' fee' k v 0x14 2 digest flags ⟨coins.map Coin.output, i, tx⟩)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0 :: 0x14 :: digest)
    (held : tx.inputWitness i = [sig, key]) (active : flags.witness = true)
    (yes : Script.castToBool digest = true)
    (sigItem : NewEngine.SliceAt m wit sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (wit + word 24) keyPtr (word key.length) (word keyCap))
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ sigCap ∧ sigCap < 2 ^ 63) ∧ key.length ≤ keyCap ∧ keyCap < 2 ^ 63)
    (even : ra &&& ~~~1 = ra) (space : programCost H V E fee fee' ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧
      (u.regs 10 == 0) = Script.scriptCheck flags coins i tx ∧ ∀ x, I x → u.mem x = m x) t := by
  have rule := Spend.scriptCheck_keyHashPair (flags := flags) ordered selected spent left right
    held active h.hash
  rw [yes, decide_eq_true sizes, Bool.true_and, Bool.true_and] at rule
  refine executeProgramRun services concats h yes sigItem keyItem sigRead keyRead sizes caps even
    space pc link top thread ptr mem fun u pc sp g' answer kept => .done ⟨pc, sp, g', ?_, kept⟩
  rw [rule, Bool.eq_iff_iff, answer]
  rcases Spend.keyHashAnswer flags ⟨coins.map Coin.output, i, tx⟩ .witnessV0 digest sig key with
    _ | _ | _ <;> simp [Spend.passes]

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
