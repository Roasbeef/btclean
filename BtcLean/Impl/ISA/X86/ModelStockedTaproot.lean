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
open BtcLean.Impl.ISA.Spend (WitnessFits split_items versionOneScript)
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
  {annex : Option (List UInt8)} {sc : Word}

/-- The inputs of the example for Taproot are inputs of the larger example. -/
theorem stored_relied (h : Stored x) : Lasting Relied old x := by
  rcases h with ⟨low | ⟨low, top⟩, free⟩ | ⟨high, -⟩
  · refine ⟨.inl (.inl ⟨low, free⟩), ?_⟩
    rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl]
    omega
  · refine ⟨.inl (.inr (.inl ⟨low, top⟩)), ?_⟩
    rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl]
    omega
  · exact relied_high high

/-- The supplies for a script path are enough for every Taproot spend with an early verdict. -/
private theorem taproot_of (l : Fits body i input [] pk) (r : Room ledge items)
    (tree : TreeSupplies permissions linkedLibrary heap (seat 4272) costs Stored
      (stocked body i input [] pk items (.one one)) body (2 ^ 30) levy 3768 (fare most) 166 most) :
    TaprootSupplies permissions linkedLibrary heap (seat 4272) costs
      (Lasting Relied old) (stocked body i input [] pk items (.one one)) body (2 ^ 30) levy 3768
      (fare most) 166 most := by
  have spend : Linked permissions Stored (stocked body i input [] pk items (.one one))
      (spend, btcdAMD64VerifyTaprootKeySpend) :=
    tap_texts l r (by simp [code, keySpend])
  have both : TaprootSupplies permissions linkedLibrary heap (seat 4272) costs Stored
      (stocked body i input [] pk items (.one one)) body (2 ^ 30) levy 3768 (fare most) 166 most :=
    ⟨{ tree.toTapSupplies with
      spend := spend
      tools := tree.build
      least := by decide }, tree⟩
  exact both.steady fun _ h => ⟨stored_relied h, rfl⟩

/-- The linked program and the library of the example meet the premises about Execute on a Taproot
output, also for a tapscript. -/
theorem stocked_leaf (l : Fits body i input [] pk) (r : Room ledge items) :
    TaprootSupplies permissions linkedLibrary heap (seat 4272) costs
        (Lasting Relied old) (stocked body i input [] pk items (.one one)) body (2 ^ 30) levy 3768
        (fare leafLimit) 166 leafLimit ∧
      LeafSupplies permissions linkedLibrary heap (seat 4272) costs
        (Lasting Relied old) (stocked body i input [] pk items (.one one)) body (2 ^ 30) levy 3768
        (fare leafLimit) 166 leafLimit leafRates annex script := by
  have leaf : LeafSupplies permissions linkedLibrary heap (seat 4272) costs Stored
      (stocked body i input [] pk items (.one one)) body (2 ^ 30) levy 3768 (fare leafLimit) 166
      leafLimit leafRates annex script := leaf_supplies l r
  exact ⟨taproot_of l r leaf.toTreeSupplies, leaf.steady fun _ h => ⟨stored_relied h, rfl⟩⟩

/-- What the check of the witness takes at most from the heap. -/
theorem taproot_budget (witness : List (List UInt8)) :
    taprootBudget heap (2 ^ 30) (fare leafLimit) 166 witness ≤ purse := by
  have c1 := charge_le 1
  have c24 := charge_le 24
  have c32 := charge_le 32
  have c40 := charge_le 40
  have c64 := charge_le 64
  have c72 := charge_le 72
  have c120 := charge_le 120
  have c160 := charge_le 160
  have fee : fare leafLimit = 32032804 := by decide
  have one : (annexChoice 0 (annex? witness)).length ≤ 1 := by
    unfold annexChoice
    split <;> simp
  have cost : annexCost heap (fare leafLimit) * (annexChoice 0 (annex? witness)).length ≤
      annexCost heap (fare leafLimit) := (Nat.mul_le_mul_left _ one).trans (Nat.mul_one _).le
  have pair : pairCost heap (fare leafLimit) ≤ fare leafLimit + 71 := by
    unfold pairCost
    omega
  have nodes : min 128 ((((stripAnnex witness).getLast?.getD []).length - 33) / 32) *
      pairCost heap (fare leafLimit) ≤ 128 * pairCost heap (fare leafLimit) :=
    Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  unfold taprootBudget WitnessTap.tapBudget treeCost earlyCost WitnessTree.checkCost commitCost
    rootCost leafCost keyCost
  unfold WitnessKeyPath.keyCost spendCost buildCost parseCost verifyCost totalCost bodyCost purse
  unfold annexCost at cost ⊢
  generalize min 128 ((((stripAnnex witness).getLast?.getD []).length - 33) / 32) *
    pairCost heap (fare leafLimit) = total at *
  generalize pairCost heap (fare leafLimit) = half at *
  rw [fee] at *
  generalize heap.charge 24 = a, heap.charge 32 = b, heap.charge 40 = c, heap.charge 64 = d,
    heap.charge 72 = e, heap.charge 120 = f, heap.charge 160 = g, heap.charge 1 = h at *
  omega

/-- For the witness of a Taproot output with the key `key`, the example has supplies that cover both
the key path and the script path. The witness is any one that fits in a block. -/
theorem stocked_paths (l : Fits body i input [] pk) (r : Room ledge items)
    (fits : WitnessFits items) :
    ∃ call extra most, 434 ≤ most ∧
      (∀ x ∈ items, x.length < 2 ^ 31 ∧
        (Script.Sighash.serializeScriptCode x).length + 1 ≤ most) ∧
      TaprootSupplies permissions linkedLibrary heap (seat 4272) costs
        (Lasting Relied old) (stocked body i input [] pk items (.one one)) body (2 ^ 30) levy 3768
        call extra most ∧
      TapscriptSupplies permissions linkedLibrary heap (seat 4272) costs
        (Lasting Relied old) (stocked body i input [] pk items (.one one)) body (2 ^ 30) levy 3768
        call extra most purse key items ∧
      taprootBudget heap (2 ^ 30) call extra items ≤ purse := by
  refine ⟨fare leafLimit, 166, leafLimit, by decide,
    fun x mem => ⟨(fits.item mem).trans_lt (by decide), fits.code mem⟩,
    (stocked_leaf (annex := none) (script := []) l r).1, fun control script inputs split _ => ?_,
    taproot_budget _⟩
  have less : inputs.length ≤ 4000000 := by
    have parts := congrArg List.length split
    have := (split_items split).2.1
    have := fits.count
    simp only [List.length_reverse, List.length_cons] at parts
    omega
  have light : Script.witnessSerializedSize items + 50 ≤ 4000050 := Nat.add_le_add_right fits 50
  have budget := leaf_budget (control := control)
    (fits.item (List.mem_of_getElem? (split_items split).2.2.2)) less light
  exact ⟨leafRates, (stocked_leaf l r).2, by omega, budget.trans (by decide),
    fun _ => ⟨spares, long_supplies (by omega),
      (Nat.add_le_add_right budget _).trans (by decide)⟩⟩

/-- What NewEngine relies on contains the cached hashes and the spent output. -/
theorem relied_around : Around ledge (Seen permissions (Lasting Relied old)) := fun x lo hi => by
  rw [show ledge.toNat = 0x7e0000000000 from rfl] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, relied_high (by omega)⟩

/-- The memory meets the premises about the caller of a Taproot spend. -/
theorem stocked_given (l : Fits ctx.tx.body i input [] (versionOneScript key))
    (r : Room ledge items) (least : 434 ≤ most) (small : ∀ x ∈ items, x.length < 2 ^ 31 ∧
      (Script.Sighash.serializeScriptCode x).length + 1 ≤ most) (index : ctx.index = i)
    (coin : ctx.spentOutputs[i]? = some o) (right : o.scriptPubKey.code.val = versionOneScript key)
    (size : key.length = 32) :
    TaprootArguments permissions (Lasting Relied old)
      (stocked ctx.tx.body i input [] (versionOneScript key) items
        (.one (ctx.spentOutputs, o.value.toBitVec)))
      (asking flags i (versionOneScript key) o.value.toBitVec (sc := sc)) ctx (record ledge)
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
      exact ((stocked_same r (by omega) (by omega)).trans (start_low (by omega))).trans
        (Spend.SplitFixture.lockingWith l.front j lt)
    · rw [right, Loop.key_length size]
      omega

end BtcLean.Impl.ISA.X86.Model
