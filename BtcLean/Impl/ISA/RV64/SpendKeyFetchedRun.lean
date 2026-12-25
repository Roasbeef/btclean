import BtcLean.Impl.ISA.RV64.KeyPathFetchedSpend
import BtcLean.Impl.ISA.RV64.SpendKeyFetched
import BtcLean.Impl.ISA.RV64.SpendKeyRun

/-!
  # A Taproot key spend with a fetcher in the concrete state on RV64

  Checked claims:
  * Started in this state, btcd answers as the Script rule, for every signature
    and annex of at most 520 bytes, every hash type and every amount. No
    assumption about the memory, the stack or the runtime is left.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyPath

set_option maxRecDepth 32768

variable {key sig : List UInt8} {annex : Option (List UInt8)} {flags : Script.Flags}

/-- btcd's NewEngine and Execute, started in the concrete state with a fetcher,
answer as the Script rule for every signature and every annex of at most 520
bytes, for every hash type. No assumption about the memory, the stack or the
runtime is left. -/
theorem runs_taprootFetched {coin : Coin} (size : key.length = 32) (short : sig.length ≤ 520)
    (small : ∀ a ∈ annex, a.length ≤ 520)
    (tag : ∀ a ∈ annex, a.head? = some Script.Taproot.annexTag)
    (rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true)
    (yes : Script.castToBool key = true)
    (pays : coin.output.scriptPubKey.code.val = keyLock key) :
    ∃ vm pair main alt q s,
      ReturnedWith access Live respond old vm pair main alt (keyRegs flags fetcherTable fetcher)
        (fetchMem key short small coin.output) 0x40010000 (word 0) 1 0x40000200 fetchBase fetcher
        q s ∧
      Served access (library arena) (fun t => t.pc = 0x10000 ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags [coin] 0
          (keySpending key short small (fetching coin.output.value))) (invoke s 0x10000) := by
  have body := keySpending_body size short small (fetching coin.output.value)
  have list := key_inputs size (keyWit short small (fetching coin.output.value))
  have h := taprootFetched (flags := flags) size short small (coin := coin.output) tag rules yes
    pays body
  rw [← responds]
  exact agree_taprootFetched (coins := [coin]) (coin := coin) h (by rw [body, list]; rfl)
    (by rw [body, list]; rfl) rfl (input_script none_short (keyLock_short size)) pays
    (by cases annex <;> rfl)

end BtcLean.Impl.ISA.RV64.Example
