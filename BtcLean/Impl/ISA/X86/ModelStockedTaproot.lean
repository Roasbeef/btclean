import BtcLean.Impl.ISA.X86.EngineTaproot
import BtcLean.Impl.ISA.X86.ModelEngineNative
import BtcLean.Impl.ISA.X86.ModelFetcher
import BtcLean.Impl.ISA.X86.ModelLeafSpends

/-!
  # Taproot outputs in the example with every kind of spend on x86-64

  The example memory for all kinds of spends holds the fetcher, the cached
  hashes and the spent output in the same places as the example for Taproot.

  Checked claims:
  * The linked program and the library of the example meet the premises about
    Execute on a Taproot output, also for a tapscript.
  * One set of supplies covers the check of any witness of such an output.
  * The memory meets the premises about the caller of such a spend.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.KeyFixture (Around record)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (commitCost keyCost leafCost pairCost rootCost)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_items versionOneScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room things things_bytes)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Impl.ISA.X86.WitnessKeyPath hiding keyCost
open BtcLean.Impl.ISA.X86.WitnessTree
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex? stripAnnex)

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {pk key : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {ctx : SpendContext} {amount : Word}
  {one : List TxOut × Word} {x : Word} {o : TxOut} {most : Nat} {script : List UInt8}
  {annex : Option (List UInt8)}

/-- The longest message of a spend with an early verdict. -/
def message : Nat := 2 ^ 31 + 64

/-- The longest message of a tapscript spend. A signature check then takes at most 1 GiB. -/
def leafLimit : Nat := 2 ^ 21

/-- The inputs of the example for Taproot are inputs of the larger example. -/
theorem stored_relied (h : Stored x) : Lasting Relied old x := by
  rcases h with low | ⟨high, -⟩
  · refine ⟨.inl (.inl low), ?_⟩
    have := low.1
    rw [BitVec.toNat_sub, show old.toNat = 0x600000000000 from rfl]
    omega
  · exact relied_high high

/-- The supplies for a script path are enough for every Taproot spend with an early verdict. -/
private theorem taproot_of (l : Fits body i input [] pk) (r : Room ledge items)
    (tree : TreeSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs Stored
      (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880 (fare most) 166 most) :
    TaprootSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs
      (Lasting Relied old) (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880
      (fare most) 166 most := by
  have spend : Linked permissions Stored (stocked body i input [] pk items (some one))
      (spend, btcdAMD64VerifyTaprootKeySpend) :=
    tap_texts l r (by simp [code, keySpend])
  have both : TaprootSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs Stored
      (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880 (fare most) 166 most :=
    ⟨{ tree.toTapSupplies with
      spend := spend
      tools := tree.build
      least := by decide }, tree⟩
  exact both.steady fun _ h => ⟨stored_relied h, rfl⟩

/-- The linked program and the library of the example meet the premises about Execute on a Taproot
output. -/
theorem stocked_taproot (l : Fits body i input [] pk) (r : Room ledge items) :
    TaprootSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs
      (Lasting Relied old) (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880
      (fare message) 166 message :=
  taproot_of l r (tree_supplies l r)

/-- They also meet them with the limits of the example for a tapscript. -/
theorem stocked_leaf (l : Fits body i input [] pk) (r : Room ledge items)
    (short : script.length ≤ 10000) :
    TaprootSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs
        (Lasting Relied old) (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880
        (fare leafLimit) 166 leafLimit ∧
      LeafSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs
        (Lasting Relied old) (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880
        (fare leafLimit) 166 leafLimit (flat (2 ^ 30)) annex script := by
  have leaf : LeafSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs Stored
      (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880 (fare leafLimit) 166
      leafLimit (flat (2 ^ 30)) annex script :=
    leaf_supplies l r short (by decide) le_rfl (by decide)
  exact ⟨taproot_of l r leaf.toTreeSupplies, leaf.steady fun _ h => ⟨stored_relied h, rfl⟩⟩

/-- What the check of the witness takes at most from the heap. -/
theorem taproot_budget (witness : List (List UInt8)) (few : most ≤ message) :
    taprootBudget heap (2 ^ 30) (fare most) 166 witness ≤ 170 * fare message := by
  have c1 := charge_le 1
  have c24 := charge_le 24
  have c32 := charge_le 32
  have c40 := charge_le 40
  have c64 := charge_le 64
  have c72 := charge_le 72
  have c120 := charge_le 120
  have c160 := charge_le 160
  have large : 2 ^ 30 + 100000 ≤ fare message := by decide
  have less : fare most ≤ fare message := by
    unfold fare
    omega
  have one : (annexChoice 0 (annex? witness)).length ≤ 1 := by
    unfold annexChoice
    split <;> simp
  have cost : annexCost heap (fare most) * (annexChoice 0 (annex? witness)).length ≤
      annexCost heap (fare most) := (Nat.mul_le_mul_left _ one).trans (Nat.mul_one _).le
  have pair : pairCost heap (fare most) ≤ fare most + 71 := by
    unfold pairCost
    omega
  have nodes : min 128 ((((stripAnnex witness).getLast?.getD []).length - 33) / 32) *
      pairCost heap (fare most) ≤ 128 * pairCost heap (fare most) :=
    Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  unfold taprootBudget WitnessTap.tapBudget treeCost earlyCost WitnessTree.checkCost commitCost
    rootCost leafCost keyCost
  unfold WitnessKeyPath.keyCost spendCost buildCost parseCost verifyCost totalCost bodyCost
  unfold annexCost at cost ⊢
  generalize min 128 ((((stripAnnex witness).getLast?.getD []).length - 33) / 32) *
    pairCost heap (fare most) = total at *
  generalize pairCost heap (fare most) = half at *
  generalize fare message = top, fare most = call at *
  generalize heap.charge 24 = a, heap.charge 32 = b, heap.charge 40 = c, heap.charge 64 = d,
    heap.charge 72 = e, heap.charge 120 = f, heap.charge 160 = g, heap.charge 1 = h at *
  omega

/-- For the witness of a Taproot output with the key `key`, the example has supplies that cover both
the key path and the script path. A tapscript that runs has at most 10,000 bytes, and its witness
has at most 2,000,000 bytes. -/
theorem stocked_paths (l : Fits body i input [] pk) (r : Room ledge items)
    (few : items.flatten.length < 2 ^ 31)
    (leaf : ∀ control script inputs, (stripAnnex items).reverse = control :: script :: inputs →
      earlyVerdict key control script = none →
        script.length ≤ 10000 ∧ items.flatten.length ≤ 2000000) :
    ∃ call extra most, 434 ≤ most ∧
      (∀ x ∈ items, x.length < 2 ^ 31 ∧
        (Script.Sighash.serializeScriptCode x).length + 1 ≤ most) ∧
      TaprootSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs
        (Lasting Relied old) (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880
        call extra most ∧
      TapscriptSupplies permissions (Services.loopLibrary arena) heap (seat 3384) costs
        (Lasting Relied old) (stocked body i input [] pk items (some one)) body (2 ^ 30) levy 2880
        call extra most (10546 * levy + 10000000) key items ∧
      taprootBudget heap (2 ^ 30) call extra items ≤ 10546 * levy + 10000000 := by
  have cheap : 170 * fare message ≤ 10546 * levy + 10000000 := by decide
  have many := r.2.2.1
  have item {x : List UInt8} (mem : x ∈ items) : x.length ≤ items.flatten.length := by
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem mem)
  by_cases run : ∃ control script inputs, (stripAnnex items).reverse = control :: script :: inputs ∧
      earlyVerdict key control script = none
  · obtain ⟨control, script, inputs, split, early⟩ := run
    obtain ⟨short, light⟩ := leaf control script inputs split early
    refine ⟨fare leafLimit, 166, leafLimit, by decide, fun x mem => ?_,
      (stocked_leaf l r short (annex := none)).1, fun control' script' inputs' split' _ => ?_,
      (taproot_budget _ (by decide)).trans cheap⟩
    · have := item mem
      have := Services.code_length x
      unfold leafLimit
      omega
    obtain ⟨rfl, rfl, rfl⟩ : control = control' ∧ script = script' ∧ inputs = inputs' := by
      simpa using split.symm.trans split'
    have less : inputs.length ≤ 2000 := by
      have parts := congrArg List.length split
      have := (split_items split).2.1
      simp only [List.length_reverse, List.length_cons] at parts
      omega
    have budget := leaf_budget (base := 2 ^ 30) (most := leafLimit) (control := control) short
      less le_rfl (by decide) (Script.witnessSerializedSize items + 50)
    refine ⟨flat (2 ^ 30), (stocked_leaf l r short).2, ?_, budget.trans ?_,
      fun _ => ⟨spares, long_supplies (by omega),
        (Nat.add_le_add_right budget _).trans (by decide)⟩⟩
    · have := weight_small many
      omega
    · decide
  refine ⟨fare message, 166, message, by decide, fun x mem => ?_, stocked_taproot l r,
    fun control script inputs split early => absurd ⟨control, script, inputs, split, early⟩ run,
    (taproot_budget _ le_rfl).trans cheap⟩
  have := item mem
  have := Services.code_length x
  unfold message
  omega

/-- What NewEngine relies on contains the cached hashes and the spent output. -/
theorem relied_around : Around ledge (Seen permissions (Lasting Relied old)) := fun x lo hi => by
  rw [show ledge.toNat = 0x700000000000 from rfl] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, relied_high (by omega)⟩

/-- The memory meets the premises about the caller of a Taproot spend. -/
theorem stocked_given (l : Fits ctx.tx.body i input [] (versionOneScript key))
    (r : Room ledge items) (least : 434 ≤ most) (small : ∀ x ∈ items, x.length < 2 ^ 31 ∧
      (Script.Sighash.serializeScriptCode x).length + 1 ≤ most) (index : ctx.index = i)
    (coin : ctx.spentOutputs[i]? = some o) (right : o.scriptPubKey.code.val = versionOneScript key)
    (size : key.length = 32) :
    TaprootArguments permissions (Lasting Relied old)
      (stocked ctx.tx.body i input [] (versionOneScript key) items
        (some (ctx.spentOutputs, o.value.toBitVec)))
      (asking flags i (versionOneScript key) o.value.toBitVec) ctx (record ledge)
      (things ledge items items.length) most where
  present := fun x mem _ => WitnessFixture.things_present r le_rfl x mem
  lengths := ⟨by omega, fun x mem => small _ (by
    rw [← things_bytes (base := ledge) (items := items), List.mem_reverse]
    exact List.mem_map_of_mem mem)⟩
  cached := KeyFixture.hashed r (coined_installed r) relied_around
  output := by
    have long := l.pkSmall
    refine ⟨o, by rw [index]; exact coin, KeyFixture.spent_at (script := 0x9000) r
      (by rw [right]; exact coined_installed r) relied_around ?_ (fun j lt => ?_) ?_
      (.inr (by rw [right, Loop.key_length size]; decide))⟩
    · rw [right]
      exact (Low.held (a := 0x9000) (.inl ⟨by decide, by change 0x9000 + _ ≤ _; omega⟩)).mono
        fun _ h => ⟨h.1, lasting_relied h.2⟩
    · simp only [right] at lt ⊢
      have at_ : ((0x9000 : Word) + word j).toNat = 0x9000 + j := by
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
        change (0x9000 + _) % _ = _
        omega
      exact ((stocked_same r (by omega) (by omega)).trans (ite_eq_left (by omega))).trans
        (Spend.SplitFixture.lockingWith l.front j lt)
    · rw [right, Loop.key_length size]
      omega

end BtcLean.Impl.ISA.X86.Model
