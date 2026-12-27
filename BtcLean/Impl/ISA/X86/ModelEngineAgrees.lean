import BtcLean.Impl.ISA.X86.EngineAgrees
import BtcLean.Impl.ISA.X86.ModelEngineNested
import BtcLean.Impl.ISA.X86.ModelRefusal
import BtcLean.Impl.ISA.X86.ModelScriptErrors
import BtcLean.Impl.ISA.X86.ModelStockedTaproot

/-!
  # btcd agrees with the Script check in one concrete memory on x86-64

  One memory with the linked program and one runtime meet all premises of the theorem for every
  kind of spend. So these premises hold together, and the theorem says something about btcd.

  Checked claims:
  * For every spend with two good scripts that fits in the example, btcd accepts it if and only
    if the full Script check does. A witness program can have any version, and the caller can pass
    a fetcher for spent outputs. For Taproot this covers the key path and every tapscript that fits
    in the example. The witness has at most 2,000 items, so a P2WSH script can also start with
    more items than the stack may hold after an opcode.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Spend (earlyVerdict split_items versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script
open BtcLean.Script.Taproot (stripAnnex)

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {f : Flags} {coins : List Coin} {tx : Tx}
  {coin : Coin} {amount : Word} {given : Given}

/-- The example has everything that the different kinds of spends need. -/
theorem spend_services (l : Fits body i input sig pk) (r : Room ledge items) :
    SpendServices permissions Relied respond (stocked body i input sig pk items given)
      (asking flags i pk amount) f old 0 pk := by
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded Relied old (stocked body i input sig pk items given) base text
        (UserSpan permissions.executable base text.size) :=
    stocked_symbol r (symbol_root (List.mem_append_left data mem)) (coded l mem)
  have table : Loaded Relied old (stocked body i input sig pk items given) btcdAMD64ErrorITabBase
      btcdAMD64ErrorITab (UserSpan permissions.readable _ btcdAMD64ErrorITab.size) :=
    have mem : (btcdAMD64ErrorITabBase, btcdAMD64ErrorITab) ∈ data := by simp [data, constants]
    stocked_symbol r (symbol_root (List.mem_append_right code mem)) (described l mem)
  exact {
    deep := stocked_redeem l r
    nothing := box_anywhere fun _ => relied_fixed
    helpers := ⟨image (by simp [code, engine]), image (by simp [code, engine]),
      image (by simp [code, OpCheckSig.texts]), table⟩
    box := refusal_runtime (stocked_used l r) fun _ => relied_busy
    code := stocked_push l r
    answers := fun _ _ few => push_runtime (stocked_used l r) few fun _ => relied_busy
    present := fun _ => by change (0x9000 : Word) ≠ 0; decide
    blocks := user_blocks }

/-- In the example, btcd accepts a spend if and only if the full Script check does. The two
scripts have at most 10,000 bytes and complete pushes. A witness program can have any version. The
caller passes nil or a fetcher, and for a Taproot output it passes a fetcher that knows the spent
outputs. A tapscript has at most 10,000 bytes, and its witness has at most 2,000,000 bytes. -/
theorem engine_agrees_example (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (first : Good sig) (second : Good pk) (paired : flags.witness = true → flags.p2sh = true)
    (many : (tx.inputWitness i).length ≤ 2000)
    (few : (tx.inputWitness i).flatten.length < 2 ^ 31)
    (fetcher : ∀ key, flags.witness = true ∧ flags.taproot = true → key.length = 32 →
      pk = versionOneScript key →
        given = some (coins.map Coin.output, coin.output.value.toBitVec) ∧
          ∀ control script inputs,
            (stripAnnex (tx.inputWitness i)).reverse = control :: script :: inputs →
              earlyVerdict key control script = none →
                script.length ≤ 10000 ∧ (tx.inputWitness i).flatten.length ≤ 2000000) :
    Agrees permissions (Services.loopLibrary arena) Relied Fixed (Lasting Relied old)
      respond (stocked tx.body i input sig pk (tx.inputWitness i) given) (asking flags i pk
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec) f old 0 0x400000 0xc000
      (word sig.length) sig (scriptCheck flags coins i tx) := by
  have l := fits_of bounds selected left first.1 second.1
  have small : (tx.inputWitness i).flatten.length ≤ 2 ^ 40 := by omega
  have r := ledge_room many small
  have h := witness_caller (ctx := ⟨coins.map Coin.output, i, tx⟩) (f := f) (flags := flags)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec) (depth := 3384)
    (n := 10000 * levy + (10546 * levy + 10000000)) (given := given) l r rfl first.2 second.2 paired
    rfl (by decide) (by decide)
  obtain ⟨g, more⟩ := witness_supplies_at (given := given) costs.stack l r
  refine h.agrees g more (script_errors l r) (spend_services l r)
    (fun _ => stocked_arguments l r small rfl rfl (UInt64.ofBitVec_toBitVec _))
    (fun _ ver _ => .inl ⟨stocked_hashes r small ver,
      stocked_fetching l r (by decide) (by decide)⟩) (fun key on nil size eq => ?_)
    copy_cheap (fun _ => long_witness (stocked_few r)) nested_reserve ordered
    selected spent left right
  subst nil eq
  obtain ⟨rfl, leaf⟩ := fetcher key on size rfl
  refine ⟨fun _ => ?_, fun nil => absurd nil (show WitnessFixture.cache ledge ≠ 0 by decide)⟩
  have coin' : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).spentOutputs[i]? =
      some coin.output := by simp [spent]
  have worth : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec =
      coin.output.value.toBitVec := by simp [SpendContext.amount, spent]
  have cheap : 170 * fare message ≤ 10546 * levy + 10000000 := by decide
  have item {x : List UInt8} (mem : x ∈ tx.inputWitness i) :
      x.length ≤ (tx.inputWitness i).flatten.length := by
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem mem)
  have fetches := fun cap hash => stocked_fetches (cap := cap) (hash := hash)
    (one := (coins.map Coin.output, coin.output.value.toBitVec))
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)
    (flags := flags) l r (depth := 3384)
    (room := 10000 * levy + (10546 * levy + 10000000)) (f := f) (by decide) (by decide)
  by_cases run : ∃ control script inputs,
      (stripAnnex (tx.inputWitness i)).reverse = control :: script :: inputs ∧
        earlyVerdict key control script = none
  · obtain ⟨control, script, inputs, split, early⟩ := run
    obtain ⟨short, light⟩ := leaf control script inputs split early
    refine ⟨_, _, _, _, _, _, _, fare leafLimit, 166, leafLimit, fetches _ _,
      (stocked_leaf l r short (annex := none)).1, ?_, fun control' script' inputs' split' _ => ?_,
      (taproot_budget _ (by decide)).trans cheap⟩
    · rw [worth]
      refine stocked_given (ctx := ⟨coins.map Coin.output, i, tx⟩) l r (by decide)
        (fun x mem => ?_) rfl coin' right size
      have := item mem
      have := Services.code_length x
      unfold leafLimit
      omega
    · obtain ⟨rfl, rfl, rfl⟩ : control = control' ∧ script = script' ∧ inputs = inputs' := by
        simpa using split.symm.trans split'
      have less : inputs.length ≤ 2000 := by
        have parts := congrArg List.length split
        have := (split_items split).2.1
        simp only [List.length_reverse, List.length_cons] at parts
        omega
      have budget := leaf_budget (base := 2 ^ 30) (most := leafLimit) (control := control) short
        less le_rfl (by decide)
      refine ⟨(stocked_leaf l r short).2, ?_, budget.trans ?_,
        fun _ => ⟨spares, long_supplies (by omega),
          (Nat.add_le_add_right budget _).trans (by decide)⟩⟩
      · have := weight_small many
        change witnessSerializedSize (tx.inputWitness i) + 50 < _
        omega
      · decide
  · refine ⟨_, _, _, _, _, _, _, fare message, 166, message, fetches _ _, stocked_taproot l r, ?_,
      fun control script inputs split early => absurd ⟨control, script, inputs, split, early⟩ run,
      (taproot_budget _ le_rfl).trans cheap⟩
    rw [worth]
    refine stocked_given (ctx := ⟨coins.map Coin.output, i, tx⟩) l r (by decide)
      (fun x mem => ?_) rfl coin' right size
    have := item mem
    have := Services.code_length x
    unfold message
    omega

end BtcLean.Impl.ISA.X86.Model
