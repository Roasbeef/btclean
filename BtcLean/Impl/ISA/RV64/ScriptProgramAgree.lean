import BtcLean.Impl.ISA.RV64.ProgramExecute
import BtcLean.Impl.ISA.RV64.ScriptProgramStart
import BtcLean.Impl.ISA.Spend.WitnessRules

/-!
  # P2WSH with a key hash script on btcd for RV64

  Checked claims:
  * On the engine for a version-zero program of 32 bytes, Execute agrees with
    the Script rule for a witness of a signature, a key and a key hash script
    with the committed hash, if the program is true as a stack element. The
    signature and the key have at most 520 bytes. This includes every wrong key
    and every wrong signature.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Services)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (ProgramOpened keyHashFinish pairCost)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {I : Word → Prop}
  {m : Memory}
  {old g vm pair main ra data cap prog room wit wcap txs sigPtr keyPtr q space : Word}
  {digest inner sig key : List UInt8} {flags : Script.Flags} {t : State} {i : Nat}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {depth e fee e' fee' k v sigCap keyCap : Nat}

/-- What the spend takes from the heap at most. -/
def scriptHashCost (H : GoHeap) (V E : Service) (hash fee : Nat) : Nat :=
  H.charge 24 + scriptCost H 2 + pairCost H V E hash fee

/-- Execute agrees with the Script rule. -/
theorem agree_executeScript (services : Services p lib H S V E e fee e' fee' k)
    (concats : Concats p lib H) (tools : ScriptTools p lib H I m v)
    (h : ProgramOpened p lib H I S V E m old g vm pair main data cap prog room wit wcap txs depth
      e e' fee' k v 0x20 3 digest flags ⟨coins.map Coin.output, i, tx⟩)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0 :: 0x20 :: digest)
    (held : tx.inputWitness i = [sig, key, Script.payToPubKeyHashScript inner])
    (active : flags.witness = true) (yes : Script.castToBool digest = true)
    (width : inner.length = 20)
    (hash : Sha256.sha256 (Script.payToPubKeyHashScript inner) = digest)
    (sigItem : NewEngine.SliceAt m wit sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (wit + word 24) keyPtr (word key.length) (word keyCap))
    (scriptItem : NewEngine.SliceAt m (wit + word 48) q 25 space)
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (parsed : ParseInput p I m old g q space (Script.payToPubKeyHashScript inner))
    (view : Span p.readable q 25) (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ sigCap ∧ sigCap < 2 ^ 63) ∧ key.length ≤ keyCap ∧ keyCap < 2 ^ 63)
    (even : ra &&& ~~~1 = ra) (free : scriptHashCost H V E fee fee' ≤ H.room m)
    (pc : t.pc = btcdRV64ExecuteBase) (link : t.regs 1 = ra) (top : t.regs 2 = old + 200)
    (thread : t.regs 27 = g) (ptr : t.regs 10 = vm) (mem : t.mem = m) :
    Served p lib (fun u => u.pc = ra ∧ u.regs 2 = old + 200 ∧ u.regs 27 = g ∧
      (u.regs 10 == 0) = Script.scriptCheck flags coins i tx ∧ ∀ x, I x → u.mem x = m x) t := by
  have total : (Script.payToPubKeyHashScript inner).length = 25 := Spend.keyHashLength width
  have thirty : digest.length = 32 := h.hash
  have encoded : 0 :: 0x20 :: digest = Spend.versionZeroScript digest := by
    simp [Spend.versionZeroScript, Script.pushEncoding, thirty]
  have rule := Spend.scriptCheck_witnessScriptKeyHash flags ordered selected spent left
    (right.trans encoded) thirty width held
  rw [yes, active, hash, decide_eq_true rfl, decide_eq_true sizes.1, decide_eq_true sizes.2] at rule
  simp only [Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_true] at rule
  unfold scriptHashCost at free
  refine (scriptEntered (items := 2) (size := fun j => if j = 0 then sig.length else key.length)
    tools services h yes (by decide) ?_ ?_ ?_ ⟨by omega, by omega⟩ parsed (by rwa [total]) hash
    (by omega) pc link top thread ptr mem).bind ?_
  · intro j lt
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simpa [word] using sigItem.2.1
    · exact keyItem.2.1
  · intro j lt
    split <;> omega
  · rw [total]
    exact ⟨by simpa [word] using scriptItem.1, by simpa [word, BitVec.add_assoc] using
      scriptItem.2.1,
      by simpa [word, BitVec.add_assoc] using scriptItem.2.2⟩
  rintro u2 ⟨⟨heap, arr, done⟩, cached2⟩
  refine keyHashFinish services concats h done width cached2 sigItem keyItem sigRead keyRead sizes
    caps even (by have := done.grown.room; omega) fun u pc sp g' answer kept =>
      .done ⟨pc, sp, g', ?_, kept⟩
  rw [rule, Bool.eq_iff_iff, answer, show Spend.inputSpend coins i tx =
    ⟨coins.map Coin.output, i, tx⟩ from rfl]
  rcases Spend.keyHashAnswer flags ⟨coins.map Coin.output, i, tx⟩ .witnessV0 inner sig key with
    _ | _ | _ <;> simp [Spend.passes]

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
