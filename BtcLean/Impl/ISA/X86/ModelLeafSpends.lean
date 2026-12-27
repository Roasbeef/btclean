import BtcLean.Impl.ISA.X86.LeafEngine
import BtcLean.Impl.ISA.X86.LoopRedeemLibrary
import BtcLean.Impl.ISA.X86.ModelManyItems
import BtcLean.Impl.ISA.X86.ModelTaprootSpends
import BtcLean.Impl.ISA.X86.ModelTreeSpends

/-!
  # btcd agrees with Script on tapscripts in a concrete memory on x86-64

  The theorem about a spend by a tapscript has premises about the caller, the linked program, the
  runtime and the libraries. This module meets all of them with the memory and the library of the
  key path, so the premises cannot contradict each other. What remains are statements about the
  transaction and about its size.

  Checked claims:
  * The memory and the library of the example meet the premises about Execute.
  * For every tapscript that fits in the example, NewEngine returns an engine, and Execute agrees
    with the full Script check. The script can have every opcode except OP_SUCCESS.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_items versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.WitnessFixture (Room things things_bytes)
open BtcLean.Impl.ISA.X86.SigAdd (addCost)
open BtcLean.Impl.ISA.X86.Taproot (CallTools annexChoice annexCost bodyCost buildCost leafChoices
  parseCost scriptCost totalCost)
open BtcLean.Impl.ISA.X86.WitnessTree
open BtcLean.Script
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {pk key control script : List UInt8}
  {items inputs : List (List UInt8)} {outs : List TxOut} {amount : Word} {flags : Script.Flags}
  {f : Flags} {coins : List Coin} {tx : Tx} {coin : Coin} {annex : Option (List UInt8)}
  {ext : Script.Sighash.ScriptPathExtension}

/-- The longest message of a library call, and the heap that one call takes at most. -/
def leafLimit : Nat := 2 ^ 24

private theorem limit_charge : arena.heap.charge leafLimit ≤ leafLimit := by
  change 8 * ((leafLimit + 7) / 8) ≤ leafLimit
  decide

/-- The code and the library calls of the signature opcodes. -/
private theorem call_tools (l : Fits body i input [] pk) (r : Room ledge items) :
    CallTools permissions (Services.loopLibrary arena) heap (8 + costs.stack) Stored
      (minted body i input pk items outs amount) costs.stack leafLimit leafLimit where
  build := tap_tools l r (by decide) (by decide) limit_charge
  texts := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply tap_texts l r <;>
      simp [code, OpCheckSig.texts, tapscript, Taproot.annexed]

/-- One signature check takes at most 1 GiB. -/
private theorem check_small : Taproot.checkCost heap leafLimit ext annex + heap.charge 1 ≤ 2 ^ 30 ∧
    addCost heap leafLimit ext annex ≤ 2 ^ 30 := by
  have c1 := charge_le 1
  have c9 := charge_le 9
  have c24 := charge_le 24
  have c32 := charge_le 32
  have c40 := charge_le 40
  have c64 := charge_le 64
  have c120 := charge_le 120
  have c160 := charge_le 160
  have few : (leafChoices 0 0 ext annex).length ≤ 2 := by
    unfold leafChoices annexChoice
    split <;> simp
  have cost : annexCost heap leafLimit * (leafChoices 0 0 ext annex).length ≤
      annexCost heap leafLimit * 2 := Nat.mul_le_mul_left _ few
  unfold addCost Taproot.checkCost buildCost parseCost scriptCost totalCost bodyCost
  unfold annexCost at cost ⊢
  unfold leafLimit at *
  omega

/-- The linked program and the library of the example meet the premises about Execute. -/
theorem leaf_supplies (l : Fits body i input [] pk) (r : Room ledge items)
    (short : script.length ≤ 10000) :
    LeafSupplies permissions (Services.loopLibrary arena) heap (seat 2720) costs Stored
      (minted body i input pk items outs amount) body (2 ^ 30) dues 2216 leafLimit 166 leafLimit
      annex script where
  toTapSupplies := tap_supplies l r
  build := tap_tools l r (by decide) (by decide) limit_charge
  tree := tree_tools l r (by decide) (by decide) limit_charge
  scan := tap_texts l r (by simp [code, scriptPath])
  pay n few := by
    have := charge_le n
    have := charge_le 24
    omega
  least := by decide
  tools := call_tools l r
  add := tap_texts l r (by simp [code, others])
  grows := (Services.redeem_services usable 16).guarded
  zero := by
    change ¬(0x1000 ≤ (0 : Word).toNat ∧ _)
    simp
  wide := le_rfl
  items := by decide
  leafPrice j perms heapAt whole same deep rich :=
    prices_at 16 heapAt perms l.bounds whole (by rw [same]; exact short) deep rich
  check _ := check_small

/-- What a tapscript takes at most from the heap. -/
theorem leaf_budget (short : script.length ≤ 10000) (few : inputs.length ≤ 2000) :
    engineBudget heap dues leafLimit 166 control inputs.length script.length ≤ 10100 * dues := by
  have c24 := charge_le 24
  have c32 := charge_le 32
  have c40 := charge_le 40
  have c64 := charge_le 64
  have c72 := charge_le 72
  have c96 := charge_le 96
  have cn := charge_le (24 * inputs.length)
  have size : script.length * dues ≤ 10000 * dues := Nat.mul_le_mul_right _ short
  have pair : Taproot.pairCost heap leafLimit ≤ leafLimit + 71 := by
    unfold Taproot.pairCost
    omega
  have nodes : min 128 ((control.length - 33) / 32) * Taproot.pairCost heap leafLimit ≤
      128 * (leafLimit + 71) := Nat.mul_le_mul (Nat.min_le_left _ _) pair
  unfold engineBudget tapCost earlyCost checkCost Taproot.commitCost Taproot.rootCost
    Taproot.leafCost Taproot.keyCost WitnessStart.listCost
  generalize min 128 ((control.length - 33) / 32) * Taproot.pairCost heap leafLimit = total at *
  generalize Taproot.pairCost heap leafLimit = one at *
  have d : dues = 2 ^ 30 + 128 := rfl
  have m : leafLimit = 2 ^ 24 := rfl
  generalize script.length * dues = body at *
  generalize dues = D, leafLimit = M at *
  generalize heap.charge 24 = a, heap.charge 32 = b, heap.charge 40 = c, heap.charge 64 = e,
    heap.charge 72 = g, heap.charge (24 * inputs.length) = h at *
  omega

/-- The serialized witness is not much longer than its items. -/
theorem weight_small (few : items.length ≤ 2000) :
    witnessSerializedSize items ≤ items.flatten.length + 20000 := by
  have sum (l : List (List UInt8)) : (l.map fun x =>
      (CompactSize.encode (UInt64.ofNat x.length)).length + x.length).sum ≤
        l.flatten.length + 9 * l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x rest ih =>
      have := CompactSize.encode_length_le (UInt64.ofNat x.length)
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
        List.length_cons]
      omega
  have := sum items
  have := CompactSize.encode_length_le (UInt64.ofNat items.length)
  unfold witnessSerializedSize
  omega

/-- From NewEngine's entry to Execute's return, btcd agrees with the full Script check on every
spend by a tapscript that fits in the example. The witness can have an annex, up to 2,000 items
and up to 16,000,000 bytes, and the script up to 10,000 bytes. No assumption about the machine is
left. -/
theorem engine_leaf_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key) (size : key.length = 32)
    (paired : flags.p2sh = true) (active : flags.witness = true ∧ flags.taproot = true)
    (split : (stripAnnex (tx.inputWitness i)).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = none) (short : script.length ≤ 10000)
    (few : (tx.inputWitness i).length ≤ 2000 ∧ (tx.inputWitness i).flatten.length ≤ 16000000) :
    TapChecks tx.body i input (versionOneScript key) (tx.inputWitness i) (coins.map Coin.output)
      coin.output.value.toBitVec flags f (scriptCheck flags coins i tx) := by
  have long := Loop.key_length size
  have l := fits_of (pk := versionOneScript key) bounds selected left (Nat.zero_le _) (by omega)
  have small : (tx.inputWitness i).length ≤ 2000 ∧
      (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := by omega
  have annexed : ∀ x, annex? (tx.inputWitness i) = some x →
      (Script.Sighash.serializeScriptCode x).length ≤ leafLimit := by
    intro x found
    have := item_length (Loop.annex_mem found)
    have := Services.code_length x
    unfold leafLimit
    omega
  have less : inputs.length ≤ 2000 := by
    have parts := congrArg List.length split
    have := (split_items split).2.1
    simp only [List.length_reverse, List.length_cons] at parts
    omega
  have h := minted_signed (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (most := leafLimit) (depth := 2720) (room := 34 * dues + 20000 * dues) l small rfl rfl paired
    active size annexed (by simpa using ordered) (by simp [spent]) right (by decide) (by decide)
    (by decide)
  obtain ⟨vm, pair, main, alt, q, s, ret, run⟩ :=
    (leaf_supplies l (ledge_room small.1 small.2) short).spends h
      (by rw [things_bytes]; exact split) early ⟨by omega, by decide, by
        have := Services.code_length script
        unfold leafLimit
        omega⟩ (by
        rw [things_bytes]
        have := weight_small few.1
        omega) ((leaf_budget short less).trans (Nat.mul_le_mul_right _ (by decide)))
      (fun _ => ⟨spares, long_supplies (by omega),
        (Nat.add_le_add_right (leaf_budget short less) _).trans (by decide)⟩) selected spent
      ordered left right things_bytes.symm
  rw [size] at ret
  exact ⟨vm, pair, main, alt, q, s, ret, run⟩

end BtcLean.Impl.ISA.X86.Model
