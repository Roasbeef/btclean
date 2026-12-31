import BtcLean.Consensus.ChainParams
import BtcLean.Script.Spend.Block
import BtcLean.Script.Pq.Wayscript

/-!
  # Selecting the Waystone script rule

  The proposed fork adds one check to native version-two spends. The
  candidate block supplies the height and hash. The existing Script
  judgment still checks the scriptSig, historical flags and coin alignment.
  Only a native 32-byte version-two program needs the additional dispatch.

  Checked claims:
  * `scriptCheckAt_base` projects an accepted input to today's rule.
  * `scriptCheckAt_other` preserves every other output type.
  * `scriptCheckAt_wayscript` relates a fully activated spend to the
    standalone Wayscript interpreter.
  * `scriptsRule_inactive` recovers the original block rule before activation.
  * `scriptsRule_base` projects the entire script loop to today's rule.
-/

namespace BtcLean.Consensus.ChainParams

open Script Script.Pq.Wayscript

/-- Whether the candidate height has reached the optional Waystone deployment. -/
def waystoneActive (p : ChainParams) (height : Nat) : Bool :=
  p.waystoneHeight.any (fun first => first ≤ height)

/-- The input judgment for a block at this height and hash. Historical
exceptions still select the Script flags. Waystone only applies under WITNESS. -/
def scriptCheckAt (p : ChainParams) (height : Nat) (hash : Hash256) : ScriptCheck :=
  let flags := p.scriptFlags.blockScriptFlags height hash
  if p.waystoneActive height && flags.witness then
    fun coins i tx => scriptCheck flags coins i tx &&
      match coins[i]?.bind (fun coin => program? coin.output) with
      | none => true
      | some root => spendVerdict (verifyOutput ⟨coins.map Coin.output, i, tx⟩ root)
  else scriptCheck flags

/-- Every accepted input also passes the original check with the same block flags. -/
theorem scriptCheckAt_base {p : ChainParams} {height : Nat} {hash : Hash256}
    {coins : List Coin} {i : Nat} {tx : Tx} (h : p.scriptCheckAt height hash coins i tx = true) :
    scriptCheck (p.scriptFlags.blockScriptFlags height hash) coins i tx = true := by
  unfold scriptCheckAt at h
  split at h
  · exact (Bool.and_eq_true _ _).mp h |>.1
  · exact h

/-- A spent output other than native P2MR keeps its original verdict at every height. -/
theorem scriptCheckAt_other (p : ChainParams) (height : Nat) (hash : Hash256)
    {coins : List Coin} {i : Nat} (tx : Tx) {coin : Coin} (hi : coins[i]? = some coin)
    (h : program? coin.output = none) :
    p.scriptCheckAt height hash coins i tx =
      scriptCheck (p.scriptFlags.blockScriptFlags height hash) coins i tx := by
  unfold scriptCheckAt
  split
  · simp [hi, h]
  · rfl

/-- With all current flags and Waystone active, a well-indexed input gets
the same verdict as the standalone interpreter on the resolved outputs. -/
theorem scriptCheckAt_wayscript {p : ChainParams} {height : Nat} {hash : Hash256}
    (ha : p.waystoneActive height = true)
    (hf : p.scriptFlags.blockScriptFlags height hash = Flags.all)
    {coins : List Coin} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
    (hlen : coins.length = tx.body.inputs.val.length)
    (hi : tx.body.inputs.val[i]? = some input) (hc : coins[i]? = some coin) :
    p.scriptCheckAt height hash coins i tx =
      spendVerdict (verifyInput ⟨coins.map Coin.output, i, tx⟩) := by
  simp only [scriptCheckAt, ha, hf, show Flags.all.witness = true from rfl, Bool.and_self,
    ↓reduceIte, scriptCheck_eq _ hlen hi hc, hc, Option.bind_some, verifyInput,
    SpendContext.input, hi, List.length_map, hlen, beq_self_eq_true,
    List.getElem?_map, Option.map_some]
  cases h : verifyScript Flags.all ⟨coins.map Coin.output, i, tx⟩ input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i) with
  | error e => rfl
  | ok u => cases u; cases program? coin.output <;> rfl

/-- The block script loop uses the candidate header's hash and the running
view's spent coins, including outputs created earlier in the block. -/
def scriptsRule (p : ChainParams) (height : Nat) : Rule (List (List Coin) × Block) :=
  Rule.ofDecidable fun input =>
    BlockScriptsPass (p.scriptCheckAt height input.2.header.hash) input.1 input.2.txs.val

/-- A disabled or not yet active deployment selects the original block rule. -/
theorem scriptsRule_inactive {p : ChainParams} {height : Nat}
    (h : p.waystoneActive height = false) :
    p.scriptsRule height = connectBlockScriptsRule p.scriptFlags height := by
  simp [scriptsRule, scriptCheckAt, h, connectBlockScriptsRule]

/-- If the fork accepts a block's scripts, all original script checks
pass on the same transaction and coin lists. -/
theorem scriptsRule_base {p : ChainParams} {height : Nat} {spent : List (List Coin)}
    {b : Block} (h : (p.scriptsRule height).Holds (spent, b)) :
    (connectBlockScriptsRule p.scriptFlags height).Holds (spent, b) := by
  obtain ⟨hl, hp⟩ := (blockScriptsRule_holds_iff (p.scriptCheckAt height b.header.hash)
    spent b.txs.val).mp h
  exact connectBlockScriptsRule_holds_of_forall_scriptCheck _ _ hl fun cs tx hm hn i hi =>
    scriptCheckAt_base (hp cs tx hm hn i hi)

end BtcLean.Consensus.ChainParams
