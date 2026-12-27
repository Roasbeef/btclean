import BtcLean.Impl.ISA.Spend.WitnessCode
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
  * For every tapscript whose witness fits in a block, NewEngine returns an engine, and Execute
    agrees with the full Script check. The script can have every opcode except OP_SUCCESS.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Spend (WitnessFits earlyVerdict split_items versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.WitnessFixture (Room things things_bytes)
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
  {ext : Script.Sighash.ScriptPathExtension} {most : Nat}

/-- The longest message of a witness that fits in a block. -/
def leafLimit : Nat := 4000000

/-- The rates of the example. An opcode takes at most 1 MiB. A signature check that hashes an annex
of 4,000,000 bytes takes about 929 MB, and it has its own reserve. -/
def leafRates : Rates := ⟨2 ^ 20, 2 ^ 20 + 128, 40, 29 * fare leafLimit + 1000⟩

/-- The code and the library calls of the signature opcodes. -/
private theorem call_tools (l : Fits body i input [] pk) (r : Room ledge items)
    (small : most < 2 ^ 58) :
    CallTools permissions (Services.loopLibrary arena) heap (8 + costs.stack) Stored
      (minted body i input pk items outs amount) costs.stack (fare most) most where
  build := tap_tools l r small
  texts := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply tap_texts l r <;>
      simp [code, OpCheckSig.texts, tapscript, Taproot.annexed]

/-- One signature check allocates in at most 29 calls and for its own objects. -/
private theorem check_small :
    Taproot.checkCost heap (fare leafLimit) ext annex + heap.charge 1 ≤
        leafRates.base + leafRates.sign ∧
      heap.charge 24 + (Taproot.checkCost heap (fare leafLimit) ext annex + heap.charge 9) ≤
        leafRates.base + leafRates.sign := by
  change _ ≤ 2 ^ 20 + (29 * fare leafLimit + 1000) ∧ _ ≤ 2 ^ 20 + (29 * fare leafLimit + 1000)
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
  have cost : annexCost heap (fare leafLimit) * (leafChoices 0 0 ext annex).length ≤
      annexCost heap (fare leafLimit) * 2 := Nat.mul_le_mul_left _ few
  unfold Taproot.checkCost buildCost parseCost scriptCost totalCost bodyCost
  unfold annexCost at cost ⊢
  generalize fare leafLimit = fee at *
  generalize heap.charge 1 = a, heap.charge 9 = b, heap.charge 24 = c, heap.charge 32 = d,
    heap.charge 40 = e, heap.charge 64 = f, heap.charge 120 = g, heap.charge 160 = h at *
  omega

/-- The linked program and the library of the example meet the premises about Execute. -/
theorem leaf_supplies (l : Fits body i input [] pk) (r : Room ledge items) :
    LeafSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs Stored
      (minted body i input pk items outs amount) body (2 ^ 30) dues 2880 (fare leafLimit) 166
      leafLimit leafRates annex script where
  toTapSupplies := tap_supplies l r le_rfl
  build := tap_tools l r (by decide)
  tree := tree_tools l r (by decide)
  scan := tap_texts l r (by simp [code, scriptPath])
  pay n few := by
    have := charge_le n
    have := charge_le 24
    omega
  least := by decide
  tools := call_tools l r (by decide)
  add := tap_texts l r (by simp [code, others])
  grows := (Services.redeem_services usable costs.stack).guarded
  zero := by
    change ¬(0x1000 ≤ (0 : Word).toNat ∧ _)
    simp
  wide := by decide
  items := by decide
  leafPrice _ perms heapAt _ _ tap deep rich grow :=
    prices_tap costs.stack heapAt perms tap grow deep rich
  cheap := ⟨fun n few => by
    have := charge_le n
    have := charge_le 24
    change 2 ^ 20 + _ ≤ 2 ^ 20 + 128
    omega, by decide⟩
  check _ := check_small

/-- What a tapscript of `size` bytes with `count` inputs takes at most from the heap, if its witness
fits in a block. -/
theorem leaf_budget {size count weight : Nat} (short : size ≤ 4000000) (few : count ≤ 4000000)
    (light : weight ≤ 4000050) :
    engineBudget heap leafRates (fare leafLimit) 166 control count size weight ≤ 8 * 10 ^ 13 := by
  have c24 := charge_le 24
  have c32 := charge_le 32
  have c40 := charge_le 40
  have c64 := charge_le 64
  have c72 := charge_le 72
  have c96 := charge_le 96
  have cn := charge_le (24 * count)
  have pair : Taproot.pairCost heap (fare leafLimit) ≤ fare leafLimit + 71 := by
    unfold Taproot.pairCost
    omega
  have nodes : min 128 ((control.length - 33) / 32) * Taproot.pairCost heap (fare leafLimit) ≤
      128 * (fare leafLimit + 71) := Nat.mul_le_mul (Nat.min_le_left _ _) pair
  have one : fare leafLimit = 32032804 := by decide
  unfold engineBudget Rates.reserve leafRates tapCost earlyCost checkCost Taproot.commitCost
    Taproot.rootCost Taproot.leafCost Taproot.keyCost WitnessStart.listCost
  dsimp only
  generalize min 128 ((control.length - 33) / 32) * Taproot.pairCost heap (fare leafLimit) =
    total at *
  generalize Taproot.pairCost heap (fare leafLimit) = half at *
  rw [one] at *
  generalize heap.charge 24 = a, heap.charge 32 = b, heap.charge 40 = c, heap.charge 64 = e,
    heap.charge 72 = g, heap.charge (24 * count) = h at *
  omega

/-- From NewEngine's entry to Execute's return, btcd agrees with the full Script check on every
spend by a tapscript whose witness fits in a block. The witness can have an annex, and the script
can be longer than 10,000 bytes. No assumption about the machine is left. -/
theorem engine_leaf_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key) (size : key.length = 32)
    (paired : flags.p2sh = true) (active : flags.witness = true ∧ flags.taproot = true)
    (split : (stripAnnex (tx.inputWitness i)).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = none) (fits : WitnessFits (tx.inputWitness i)) :
    TapChecks tx.body i input (versionOneScript key) (tx.inputWitness i) (coins.map Coin.output)
      coin.output.value.toBitVec flags f (scriptCheck flags coins i tx) := by
  have long := Loop.key_length size
  have l := fits_of (pk := versionOneScript key) bounds selected left (Nat.zero_le _) (by omega)
  have small : (tx.inputWitness i).length ≤ 4000000 ∧
      (tx.inputWitness i).flatten.length ≤ 2 ^ 40 :=
    ⟨fits.count, fits.flatten.trans (by decide)⟩
  have annexed : ∀ x, annex? (tx.inputWitness i) = some x →
      (Script.Sighash.serializeScriptCode x).length ≤ leafLimit := fun x found =>
    (Nat.le_succ _).trans (fits.code (Loop.annex_mem found))
  have mem : script ∈ tx.inputWitness i := List.mem_of_getElem? (split_items split).2.2.2
  have short := fits.item mem
  have less : inputs.length ≤ 4000000 := by
    have parts := congrArg List.length split
    have := (split_items split).2.1
    have := small.1
    simp only [List.length_reverse, List.length_cons] at parts
    omega
  have h := minted_signed (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (most := leafLimit) (depth := 3384) (room := 34 * dues + 9 * 10 ^ 13) l small rfl rfl
    paired active size annexed (by simpa using ordered) (by simp [spent]) right (by decide)
    (by decide) (by decide)
  have light : witnessSerializedSize (tx.inputWitness i) + 50 ≤ 4000050 :=
    Nat.add_le_add_right fits 50
  have budget := leaf_budget (control := control) short less light
  obtain ⟨vm, pair, main, alt, q, s, ret, run⟩ :=
    (leaf_supplies l (ledge_room small.1 small.2)).spends h
      (by rw [things_bytes]; exact split) early
      ⟨by omega, by decide, fits.code mem⟩
      (by rw [things_bytes]; omega)
      (by rw [things_bytes]; exact budget.trans (by decide))
      (fun _ => ⟨spares, long_supplies (by omega), by
        rw [things_bytes]
        exact (Nat.add_le_add_right budget _).trans (by decide)⟩) selected spent
      ordered left right things_bytes.symm
  rw [size] at ret
  exact ⟨vm, pair, main, alt, q, s, ret, run⟩

end BtcLean.Impl.ISA.X86.Model
