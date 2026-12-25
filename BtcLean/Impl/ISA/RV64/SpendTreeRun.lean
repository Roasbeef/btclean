import BtcLean.Impl.ISA.RV64.SpendKeyRun
import BtcLean.Impl.ISA.RV64.SpendTreeState
import BtcLean.Impl.ISA.RV64.TreePathSpend

/-!
  # A Taproot script path in the concrete state on RV64

  Checked claims:
  * Started in this state, btcd answers as the Script rule, for every script and
    control block of at most 520 bytes that the rule decides before it runs the
    script. No assumption about the memory, the stack or the runtime is left.
  * A control block without bytes is such a case.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (ReturnedWith)
open BtcLean.Impl.ISA.RV64.WitnessTree
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

variable {key control script : List UInt8} {flags : Script.Flags} {ok : Bool}

/-- btcd's NewEngine and Execute, started in the concrete state with a fetcher,
answer as the Script rule for a script path that ends before its script runs. No
assumption about the memory, the stack or the runtime is left. -/
theorem runs_taprootTree {coin : Coin} (size : key.length = 32) (short : script.length ≤ 520)
    (small : ∀ a ∈ some control, a.length ≤ 520) (plain : annex? [script, control] = none)
    (early : earlyVerdict key control script = some ok)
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
  have h := taprootTree (flags := flags) (coin := coin.output) size short small plain rules yes
  rw [← responds]
  exact agree_treeFetched (coins := [coin]) (coin := coin) h early (by rw [body, list]; rfl)
    (by rw [body, list]; rfl) rfl (input_script none_short (keyLock_short size)) pays rfl

/-- The rule refuses an empty control block for each key and script. -/
theorem early_empty : earlyVerdict key [] script = some false := by
  simp [earlyVerdict, Script.Taproot.verifyScriptPath_eq_false_of_parse_eq_none key script
    (controlBlock := []) (by decide)]

end BtcLean.Impl.ISA.RV64.Example
