import BtcLean.Impl.ISA.RV64.KeyPathSpend
import BtcLean.Impl.ISA.RV64.SpendKeyEntry

/-!
  # A Taproot key spend in the concrete state on RV64

  The concrete state holds one signature and perhaps an annex. It meets all
  assumptions of the theorem about the Taproot key spend, so they do not
  contradict each other.

  Checked claims:
  * Started in this state, btcd answers as the Script rule, for every signature
    and annex of at most 520 bytes, unless the hash type is ANYONECANPAY. No
    assumption about the memory, the stack or the runtime is left.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyPath
open BtcLean.Script.Sighash.Taproot (anyoneCanPay)
open BtcLean.Serialize (CountedList)

set_option maxRecDepth 32768

variable {key sig : List UInt8} {annex : Option (List UInt8)} {flags : Script.Flags}

/-- The witness of the input. -/
def keyStack (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520) : WitnessStack :=
  match annex, small with
  | none, _ => ⟨[⟨sig, by omega⟩], by simp⟩
  | some a, small => ⟨[⟨sig, by omega⟩, ⟨a, by have := small a rfl; omega⟩], by simp⟩

private theorem stack_some (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520) :
    (keyStack short small).NonEmpty := by
  cases annex <;> simp [WitnessStack.NonEmpty, keyStack]

/-- The transaction of the concrete memory. Its input has the given witness. -/
def keySpending (key : List UInt8) (short : sig.length ≤ 520)
    (small : ∀ a ∈ annex, a.length ≤ 520) (extra : Spare) : Tx :=
  let body := keyBody key (keyWit short small extra)
  .segwit body.version
    ⟨[⟨Spend.TxRead.input (mem [] (keyLock key) (keyWit short small extra)) 0x40000200,
      keyStack short small⟩], by simp⟩
    body.outputs body.lockTime ⟨_, List.mem_singleton_self _, stack_some short small⟩

/-- There is one input. -/
theorem key_inputs (size : key.length = 32) (wit : Wit) : (keyBody key wit).inputs.val =
    [Spend.TxRead.input (mem [] (keyLock key) wit) 0x40000200] :=
  inputs_list none_short (keyLock_short size)

/-- The body of this transaction. -/
theorem keySpending_body (size : key.length = 32) (short : sig.length ≤ 520)
    (small : ∀ a ∈ annex, a.length ≤ 520) (extra : Spare) :
    (keySpending key short small extra).body = keyBody key (keyWit short small extra) := by
  have eq : (⟨[Spend.TxRead.input (mem [] (keyLock key) (keyWit short small extra)) 0x40000200],
      by simp⟩ : CountedList TxIn) = (keyBody key (keyWit short small extra)).inputs :=
    Subtype.ext (key_inputs size _).symm
  change TxBody.mk _ _ _ _ = _
  simp only [List.map_cons, List.map_nil]
  rw [eq]

/-- btcd's NewEngine and Execute, started in the concrete state, answer as the
Script rule for every signature and every annex of at most 520 bytes, unless the
hash type is ANYONECANPAY. No assumption about the memory, the stack or the
runtime is left. -/
theorem runs_taprootKey {coin : Coin} (size : key.length = 32) (short : sig.length ≤ 520)
    (small : ∀ a ∈ annex, a.length ≤ 520)
    (whole : ∀ t, sig[64]? = some t → anyoneCanPay t = false)
    (tag : ∀ a ∈ annex, a.head? = some Script.Taproot.annexTag)
    (rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true)
    (yes : Script.castToBool key = true)
    (pays : coin.output.scriptPubKey.code.val = keyLock key) :
    ∃ vm pair main alt s,
      ReturnedKey access Live respond old vm pair main alt (keyRegs flags 0 0)
        (keyMem key [coin.output] (keyWit short small .none)) 0x40010000 (word 0) s ∧
      Served access (library arena) (fun t => t.pc = 0x10000 ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags [coin] 0 (keySpending key short small .none))
        (invoke s 0x10000) := by
  have body := keySpending_body size short small .none
  have list := key_inputs size (keyWit short small .none)
  have h := taprootEntry (flags := flags) size short small (coin := coin.output) whole tag rules yes
    body
  rw [← responds]
  exact agree_taprootKey (coins := [coin]) (coin := coin) h (by rw [body, list]; rfl)
    (by rw [body, list]; rfl) rfl (input_script none_short (keyLock_short size)) pays
    (by cases annex <;> rfl)

end BtcLean.Impl.ISA.RV64.Example
