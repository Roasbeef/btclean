import BtcLean.Impl.ISA.X86.ModelTaprootSupplies
import BtcLean.Impl.ISA.X86.TreeGuarded
import BtcLean.Impl.ISA.X86.TreeLibrary
import BtcLean.Impl.ISA.X86.TreePathEngine

/-!
  # btcd agrees with Script on early script paths in a concrete memory on x86-64

  The theorem about a script path that ends before its script runs has premises
  about the caller, the linked program, the runtime and the libraries. This
  module meets all of them with the memory and the library of the key path, so
  the premises cannot contradict each other. What remains are statements about
  the transaction and about its size.

  Checked claims:
  - the memory and the library of the example meet the premises about Execute;
  - for every such script path that fits in the example, NewEngine returns an
    engine, and Execute agrees with the full Script check.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_items versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (TapTag)
open BtcLean.Impl.ISA.WitnessFixture (Room things things_bytes)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Impl.ISA.X86.WitnessTree
open BtcLean.Script
open BtcLean.Script.Taproot (stripAnnex)
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {body : TxBody} {i most : Nat} {input : TxIn} {pk key control script : List UInt8}
  {items inputs : List (List UInt8)} {outs : List TxOut} {amount : Word} {flags : Script.Flags}
  {f : Flags} {coins : List Coin} {tx : Tx} {coin : Coin}

/-- The longest message of a library call, and the heap that one call takes at most. -/
private def limit : Nat := 2 ^ 32

private theorem tree_sub : ∀ t ∈ treeTexts, t ∈ code := by
  unfold treeTexts
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [code, OpCheckSig.texts, Wire.lendTexts, native, keySpend, scriptPath,
    List.mem_append, List.mem_cons, true_or, or_true, and_true]

private theorem constant_sub : ∀ t ∈ treeConstants, t ∈ data := by
  unfold treeConstants
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp [data, OpCheckSig.tables, pathConstants, GoElement.base, GoElement.image]

/-- The code and the library calls for the commitment. -/
theorem tree_tools (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 62)
    (large : 64 ≤ most) (price : arena.heap.charge most ≤ most) :
    TreeTools permissions (Services.loopLibrary arena) heap Stored
      (minted body i input pk items outs amount) costs.stack most most := by
  have runtime := (Services.loop_services (p := permissions) usable 16).guarded
  have signing := runtime.signing Stored (minted body i input pk items outs amount)
  have bytes := tap_constants (outs := outs) (amount := amount) l r
    (t := (btcdAMD64ByteTypeBase, btcdAMD64ByteType)) (constant_sub _ (.head _))
  exact {
    base := (tap_tools l r small (by omega) price).verify.hash
    texts := fun t mem => tap_texts l r (tree_sub t mem)
    constants := fun t mem => tap_constants l r (constant_sub t mem)
    tags := fun k => by
      cases k <;> exact ⟨tap_constants l r (by simp [data, pathConstants, TapTag.x86]),
        tap_constants l r (by simp [data, pathConstants, TapTag.x86])⟩
    calls := (Services.tree_services usable small (by omega) bytes.1).guarded
    bytes := (Services.annex_services usable small price (by omega)).guarded
    copies := signing.copies
    compares := signing.compares
    keys := (Services.schnorr_services (p := permissions) (A := arena)).guarded
    errors := Services.error_services signing.boxes }

/-- The linked program and the library of the example meet the premises about Execute. -/
theorem tree_supplies (l : Fits body i input [] pk) (r : Room ledge items) :
    TreeSupplies permissions (Services.loopLibrary arena) heap (seat 2720) costs Stored
      (minted body i input pk items outs amount) body (2 ^ 30) dues 2216 limit 166 limit where
  toTapSupplies := tap_supplies l r
  build := tap_tools l r (by decide) (by decide) (by
    change 8 * ((limit + 7) / 8) ≤ limit
    decide)
  tree := tree_tools l r (by decide) (by decide) (by
    change 8 * ((limit + 7) / 8) ≤ limit
    decide)
  scan := tap_texts l r (by simp [code, scriptPath])
  pay n few := by
    have := charge_le n
    have := charge_le 24
    omega
  least := by decide

/-- What the check takes at most from the heap. -/
private theorem budget (control : List UInt8) :
    WitnessTap.tapBudget heap (2 ^ 30) (treeCost heap limit 166 control) ≤ 140 * limit := by
  have c24 := charge_le 24
  have c32 := charge_le 32
  have c40 := charge_le 40
  have c72 := charge_le 72
  have large : 2 ^ 30 + 100000 ≤ limit := by decide
  have pair : Taproot.pairCost heap limit ≤ limit + 71 := by
    have := charge_le 64
    unfold Taproot.pairCost
    omega
  have nodes : min 128 ((control.length - 33) / 32) * Taproot.pairCost heap limit ≤
      128 * Taproot.pairCost heap limit := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  unfold WitnessTap.tapBudget treeCost earlyCost checkCost Taproot.commitCost Taproot.rootCost
    Taproot.leafCost Taproot.keyCost
  generalize min 128 ((control.length - 33) / 32) * Taproot.pairCost heap limit = total at *
  generalize Taproot.pairCost heap limit = one at *
  generalize limit = most at *
  generalize heap.charge 24 = a, heap.charge 32 = b, heap.charge 40 = c,
    heap.charge 72 = d at *
  omega

/-- From NewEngine's entry to Execute's return, btcd agrees with the full Script check on every
script path of Taproot that ends before its script runs and that fits in the example. The
witness can have an annex and up to 1,000 items. No assumption about the machine is left. -/
theorem engine_tree_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key) (size : key.length = 32)
    (paired : flags.p2sh = true) (active : flags.witness = true ∧ flags.taproot = true)
    (split : (stripAnnex (tx.inputWitness i)).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script ≠ none)
    (few : (tx.inputWitness i).length ≤ 1000 ∧ (tx.inputWitness i).flatten.length < 2 ^ 31) :
    TapChecks tx.body i input (versionOneScript key) (tx.inputWitness i) (coins.map Coin.output)
      coin.output.value.toBitVec flags f (scriptCheck flags coins i tx) := by
  obtain ⟨ok, early⟩ := Option.ne_none_iff_exists'.mp early
  have long := Loop.key_length size
  have l := fits_of (pk := versionOneScript key) bounds selected left (Nat.zero_le _) (by omega)
  have small : (tx.inputWitness i).length ≤ 1000 ∧
      (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := by omega
  have short : script.length < 2 ^ 31 := by
    have mem := List.mem_of_getElem? (split_items split).2.2.2
    have : script.length ≤ (tx.inputWitness i).flatten.length := by
      rw [List.length_flatten]
      exact List.le_sum_of_mem (List.mem_map_of_mem mem)
    omega
  have h := minted_tap (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (amount := coin.output.value.toBitVec) (depth := 2720) (room := 34 * dues + 140 * limit) l small
    rfl rfl paired active size (by decide) (by decide)
  obtain ⟨vm, pair, main, alt, q, s, ret, run⟩ :=
    (tree_supplies l (ledge_room small.1 small.2)).spends h
      (by rw [things_bytes]; exact split) early
      ⟨short, by decide, by
        have := Services.code_length script
        unfold limit
        omega⟩ (budget _) selected spent ordered left right things_bytes.symm
  rw [size] at ret
  exact ⟨vm, pair, main, alt, q, s, ret, run⟩

end BtcLean.Impl.ISA.X86.Model
