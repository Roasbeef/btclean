import BtcLean.Impl.ISA.X86.KeyPathEngine
import BtcLean.Impl.ISA.X86.ModelTaprootSupplies

/-!
  # btcd accepts the same Taproot key spends as Script in a concrete memory on x86-64

  The theorem about a key spend has premises about the caller, the linked
  program, the runtime and the libraries. This module meets all of them with one
  memory and one library, so the premises cannot contradict each other. What
  remains are statements about the transaction and about its size.

  Checked claims:
  - the memory and the library of the example meet the premises about Execute;
  - for every key spend that fits in the example, NewEngine returns an engine,
    and Execute agrees with the full Script check.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.KeyFixture (record table)
open BtcLean.Impl.ISA.Loop (key_items)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room things things_bytes)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Impl.ISA.X86.WitnessKeyPath
open BtcLean.Script
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {pk key sig : List UInt8}
  {items : List (List UInt8)} {outs : List TxOut} {amount : Word} {flags : Script.Flags}
  {f : Flags} {coins : List Coin} {tx : Tx} {coin : Coin}

/-- The longest message of a library call, and the heap that one call takes at most. -/
private def limit : Nat := 2 ^ 40

/-- The linked program and the library of the example meet the premises about Execute. -/
theorem key_supplies (l : Fits body i input [] pk) (r : Room ledge items) :
    KeySupplies permissions (Services.loopLibrary arena) heap (seat 2720) costs Stored
      (minted body i input pk items outs amount) body (2 ^ 30) dues 2216 limit limit where
  toTapSupplies := tap_supplies l r
  spend := tap_texts l r (by simp [code, keySpend])
  tools := tap_tools l r (by decide) (by decide) (by
    change 8 * ((limit + 7) / 8) ≤ limit
    decide)
  least := by decide

/-- One item is not longer than the witness. -/
private theorem item_length {x : List UInt8} (mem : x ∈ items) :
    x.length ≤ items.flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map_of_mem mem)

private theorem annex_mem {x : List UInt8} (found : annex? items = some x) : x ∈ items := by
  unfold annex? at found
  split at found
  · split at found
    · rename_i last
      split at found
      · obtain rfl := Option.some.inj found
        exact List.mem_of_getLast? last
      cases found
    cases found
  cases found

private theorem sig_mem (shape : stripAnnex items = [sig]) : sig ∈ items := by
  unfold stripAnnex at shape
  split at shape
  · exact (List.dropLast_subset _) (by rw [shape]; exact List.mem_singleton_self _)
  rw [shape]
  exact List.mem_singleton_self _

/-- What the check takes at most from the heap. -/
private theorem budget (l : List Multisig.Item) :
    keyBudget heap limit (2 ^ 30) l ≤ 28 * limit := by
  have c1 := charge_le 1
  have c24 := charge_le 24
  have c32 := charge_le 32
  have c40 := charge_le 40
  have c64 := charge_le 64
  have c72 := charge_le 72
  have c120 := charge_le 120
  have c160 := charge_le 160
  have few : (annexChoice 0 (annex? (l.map Multisig.Item.bytes).reverse)).length ≤ 1 := by
    unfold annexChoice
    split <;> simp
  have cost : annexCost heap limit * (annexChoice 0
      (annex? (l.map Multisig.Item.bytes).reverse)).length ≤ annexCost heap limit :=
    (Nat.mul_le_mul_left _ few).trans (Nat.mul_one _).le
  unfold keyBudget WitnessTap.tapBudget keyCost spendCost buildCost parseCost verifyCost
  unfold totalCost bodyCost
  unfold annexCost at cost ⊢
  unfold limit at *
  omega

/-- From NewEngine's entry to Execute's return, btcd agrees with the full Script check on every
spend by the key path of Taproot that fits in the example. The witness has the signature and
possibly an annex. No assumption about the machine is left. -/
theorem engine_key_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key) (size : key.length = 32)
    (paired : flags.p2sh = true) (active : flags.witness = true ∧ flags.taproot = true)
    (shape : stripAnnex (tx.inputWitness i) = [sig])
    (few : (tx.inputWitness i).flatten.length ≤ 2 ^ 39) :
    TapChecks tx.body i input (versionOneScript key) (tx.inputWitness i) (coins.map Coin.output)
      coin.output.value.toBitVec flags f (scriptCheck flags coins i tx) := by
  have long := Loop.key_length size
  have l := fits_of (pk := versionOneScript key) bounds selected left (Nat.zero_le _) (by omega)
  have small : (tx.inputWitness i).length ≤ 1000 ∧
      (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := by
    have := key_items shape
    omega
  have lengths : sig.length ≤ limit ∧ ∀ x, annex? (tx.inputWitness i) = some x →
      (Script.Sighash.serializeScriptCode x).length ≤ limit := by
    unfold limit
    refine ⟨(item_length (sig_mem shape)).trans (by omega), fun x found => ?_⟩
    have := item_length (annex_mem found)
    have := Services.code_length x
    omega
  have h := minted_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (most := limit) (depth := 2720) (room := 34 * dues + 28 * limit) l small rfl rfl paired active
    size shape lengths (by simpa using ordered) (by simp [spent]) right (by decide) (by decide)
    (by decide)
  obtain ⟨vm, pair, main, alt, q, s, ret, run⟩ := h.spends
    (key_supplies l (ledge_room small.1 small.2)) (budget _) selected spent left right
    things_bytes.symm
  rw [size] at ret
  exact ⟨vm, pair, main, alt, q, s, ret, run⟩

end BtcLean.Impl.ISA.X86.Model
