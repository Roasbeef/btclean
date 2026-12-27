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
  {ext : Script.Sighash.ScriptPathExtension} {most base : Nat}

/-- The longest message. -/
private def limit : Nat := 2 ^ 22

/-- The bound for the heap of one opcode with its error. -/
private def ration : Nat := 2 ^ 31 + 128

/-- The rates of the example. One bound covers every opcode, so there is no reserve. -/
def flat (base : Nat) : Rates := ⟨base, base + 128, 0, 0⟩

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
private theorem check_small (rich : 29 * fare most + 1000 ≤ base) :
    Taproot.checkCost heap (fare most) ext annex + heap.charge 1 ≤ base + 0 ∧
      heap.charge 24 + (Taproot.checkCost heap (fare most) ext annex + heap.charge 9) ≤
        base + 0 := by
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
  have cost : annexCost heap (fare most) * (leafChoices 0 0 ext annex).length ≤
      annexCost heap (fare most) * 2 := Nat.mul_le_mul_left _ few
  unfold Taproot.checkCost buildCost parseCost scriptCost totalCost bodyCost
  unfold annexCost at cost ⊢
  generalize fare most = fee at *
  generalize heap.charge 1 = a, heap.charge 9 = b, heap.charge 24 = c, heap.charge 32 = d,
    heap.charge 40 = e, heap.charge 64 = f, heap.charge 120 = g, heap.charge 160 = h at *
  omega

/-- The linked program and the library of the example meet the premises about Execute. -/
theorem leaf_supplies (l : Fits body i input [] pk) (r : Room ledge items)
    (short : script.length ≤ 10000) (small : 520 ≤ most ∧ most < 2 ^ 58) (large : 2 ^ 30 ≤ base)
    (rich : 29 * fare most + 1000 ≤ base) :
    LeafSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs Stored
      (minted body i input pk items outs amount) body base (base + 128) 2880 (fare most) 166 most
      (flat base) annex script where
  toTapSupplies := tap_supplies l r large
  build := tap_tools l r small.2
  tree := tree_tools l r small.2
  scan := tap_texts l r (by simp [code, scriptPath])
  pay n few := by
    have := charge_le n
    have := charge_le 24
    omega
  least := by decide
  tools := call_tools l r small.2
  add := tap_texts l r (by simp [code, others])
  grows := (Services.redeem_services usable costs.stack).guarded
  zero := by
    change ¬(0x1000 ≤ (0 : Word).toNat ∧ _)
    simp
  wide := by decide
  items := small.1
  leafPrice j perms heapAt whole same _ deep rich _ :=
    prices_at costs.stack heapAt perms l.bounds whole (by rw [same]; exact short) deep
      (large.trans rich)
  cheap := ⟨fun n few => by
    have := charge_le n
    have := charge_le 24
    change base + _ ≤ base + 128
    omega, le_rfl⟩
  check _ := check_small rich

/-- What a tapscript takes at most from the heap. -/
theorem leaf_budget (short : script.length ≤ 10000) (few : inputs.length ≤ 2000)
    (large : 2 ^ 30 ≤ base) (rich : 29 * fare most + 1000 ≤ base) (weight : Nat) :
    engineBudget heap (flat base) (fare most) 166 control inputs.length script.length weight ≤
      10100 * (base + 128) := by
  have c24 := charge_le 24
  have c32 := charge_le 32
  have c40 := charge_le 40
  have c64 := charge_le 64
  have c72 := charge_le 72
  have c96 := charge_le 96
  have cn := charge_le (24 * inputs.length)
  have size : script.length * (base + 128) ≤ 10000 * (base + 128) := Nat.mul_le_mul_right _ short
  have pair : Taproot.pairCost heap (fare most) ≤ fare most + 71 := by
    unfold Taproot.pairCost
    omega
  have nodes : min 128 ((control.length - 33) / 32) * Taproot.pairCost heap (fare most) ≤
      128 * (fare most + 71) := Nat.mul_le_mul (Nat.min_le_left _ _) pair
  unfold engineBudget flat Rates.reserve tapCost earlyCost checkCost Taproot.commitCost
    Taproot.rootCost
    Taproot.leafCost Taproot.keyCost WitnessStart.listCost
  dsimp only
  rw [Nat.zero_mul, Nat.zero_mul]
  generalize min 128 ((control.length - 33) / 32) * Taproot.pairCost heap (fare most) = total at *
  generalize Taproot.pairCost heap (fare most) = one at *
  generalize script.length * (base + 128) = body at *
  generalize fare most = M at *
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
and up to 4,000,000 bytes, and the script up to 10,000 bytes. No assumption about the machine is
left. -/
theorem engine_leaf_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key) (size : key.length = 32)
    (paired : flags.p2sh = true) (active : flags.witness = true ∧ flags.taproot = true)
    (split : (stripAnnex (tx.inputWitness i)).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = none) (short : script.length ≤ 10000)
    (few : (tx.inputWitness i).length ≤ 2000 ∧ (tx.inputWitness i).flatten.length ≤ 4000000) :
    TapChecks tx.body i input (versionOneScript key) (tx.inputWitness i) (coins.map Coin.output)
      coin.output.value.toBitVec flags f (scriptCheck flags coins i tx) := by
  have long := Loop.key_length size
  have l := fits_of (pk := versionOneScript key) bounds selected left (Nat.zero_le _) (by omega)
  have small : (tx.inputWitness i).length ≤ 2000 ∧
      (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := by omega
  have annexed : ∀ x, annex? (tx.inputWitness i) = some x →
      (Script.Sighash.serializeScriptCode x).length ≤ limit := by
    intro x found
    have := item_length (Loop.annex_mem found)
    have := Services.code_length x
    unfold limit
    omega
  have less : inputs.length ≤ 2000 := by
    have parts := congrArg List.length split
    have := (split_items split).2.1
    simp only [List.length_reverse, List.length_cons] at parts
    omega
  have h := minted_signed (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (most := limit) (depth := 3384) (room := 34 * ration + 10101 * ration) l small rfl rfl
    paired active size annexed (by simpa using ordered) (by simp [spent]) right (by decide)
    (by decide) (by decide)
  have budget := leaf_budget (base := 2 ^ 31) (most := limit) (control := control) short less
    (by decide) (by decide) (witnessSerializedSize (tx.inputWitness i) + 50)
  obtain ⟨vm, pair, main, alt, q, s, ret, run⟩ :=
    (leaf_supplies l (ledge_room small.1 small.2) short (by decide) (by decide)
      (by decide)).spends h
      (by rw [things_bytes]; exact split) early ⟨by omega, by decide, by
        have := Services.code_length script
        unfold limit
        omega⟩ (by
        rw [things_bytes]
        have := weight_small few.1
        omega) (by
        rw [things_bytes]
        exact budget.trans (Nat.mul_le_mul_right _ (by decide)))
      (fun _ => ⟨spares, long_supplies (by omega), by
        rw [things_bytes]
        exact (Nat.add_le_add_right budget _).trans (by decide)⟩) selected spent
      ordered left right things_bytes.symm
  rw [size] at ret
  exact ⟨vm, pair, main, alt, q, s, ret, run⟩

end BtcLean.Impl.ISA.X86.Model
