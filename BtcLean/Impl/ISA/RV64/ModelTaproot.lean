import BtcLean.Impl.ISA.RV64.ModelTable
import BtcLean.Impl.ISA.RV64.ModelTapPrices
import BtcLean.Impl.ISA.RV64.ModelTreeCode

/-!
  # The premises for a Taproot spend in the example on RV64

  Checked claims:
  * The heap of the example is large enough for every Taproot spend whose witness items have at
    most 10,000 bytes, with and without an annex.
  * `taproot_checks`: the example has the code and the services that check a Taproot output, for
    key paths and script paths.
  * `taproot_caller`: it meets every premise about a caller that passes the hashes.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Loop (LoopFees)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (library fetchBase)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext witnessSerializedSize)
open BtcLean.Script.Sighash (serializeScriptCode)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Serialize

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

variable {c : Scene} {flags : Script.Flags} {link : Word} {depth n k : Nat} {coin : TxOut}
  {witness : List (List UInt8)} {ctx : SpendContext} {answers : State → State → Prop}

/-- A shorter script needs no more heap for one opcode. -/
theorem fees_short (few : n ≤ 10000) : LoopFees arena.strict n 32 inner fee :=
  { fees with conditions := fun k le => fees.conditions k (by omega) }

/-- The size of a witness with short items. -/
theorem witness_small (few : witness.length ≤ 2000) (short : ∀ x ∈ witness, x.length ≤ 10000) :
    witnessSerializedSize witness + 50 < 2 ^ 31 := by
  have head := CompactSize.encode_length_le (UInt64.ofNat witness.length)
  have all : (witness.map fun x => (CompactSize.encode (UInt64.ofNat x.length)).length +
      x.length).sum ≤ witness.length * 10009 := by
    have := List.sum_le_length_nsmul (witness.map fun x =>
      (CompactSize.encode (UInt64.ofNat x.length)).length + x.length) 10009 fun y mem => by
        obtain ⟨x, at_, rfl⟩ := List.mem_map.mp mem
        have one := CompactSize.encode_length_le (UInt64.ofNat x.length)
        have two := short x at_
        omega
    simpa using this
  unfold witnessSerializedSize
  omega

/-- The heap for a Taproot spend. There is also heap for a longer table of the main stack, for
2,000 items with 128 bytes for each new row. -/
theorem taproot_budget (short : ∀ x ∈ witness, x.length ≤ 10000) :
    taprootBudget arena.strict fee toll 160 24000 witness + 3 * 2000 * 128 ≤ rest := by
  have sub : ∀ x ∈ (stripAnnex witness).reverse, x.length ≤ 10000 := fun x mem => by
    have at_ := List.mem_reverse.mp mem
    unfold stripAnnex at at_
    split at at_
    · exact short x (List.mem_of_mem_dropLast at_)
    · exact short x at_
  unfold taprootBudget
  split
  · simp only [charge_eq, rest, fee]
    omega
  · have few : (Taproot.annexChoice 0 (annex? witness)).length ≤ 1 := by
      cases annex? witness <;> simp [Taproot.annexChoice]
    have some_ := Nat.mul_le_mul_left (Taproot.annexCost arena.strict toll) few
    unfold WitnessKeyPath.keyCost Taproot.spendCost Taproot.buildCost Taproot.parseCost
      Taproot.verifyCost Taproot.totalCost Taproot.bodyCost
    generalize Taproot.annexCost arena.strict toll *
      (Taproot.annexChoice 0 (annex? witness)).length = more at some_ ⊢
    unfold Taproot.annexCost at some_
    simp only [charge_eq, toll, Runtime.fare, longest, rest, fee] at some_ ⊢
    omega
  · rename_i control script _ eq
    have one := sub control (by rw [eq]; simp)
    have two := sub script (by rw [eq]; simp)
    have nodes : (control.length - 33) / 32 ≤ 312 := by omega
    have path := Nat.mul_le_mul_right (Taproot.pairCost arena.strict toll) nodes
    have steps := Nat.mul_le_mul_right fee two
    unfold Loop.leafPrice WitnessTree.treeCost WitnessTree.earlyCost WitnessTree.checkCost
      Taproot.commitCost Taproot.rootCost Taproot.leafCost Taproot.keyCost
      WitnessKeyHash.payCost
    generalize (control.length - 33) / 32 * Taproot.pairCost arena.strict toll = more
      at path ⊢
    generalize script.length * fee = turns at steps ⊢
    unfold Taproot.pairCost at path ⊢
    simp only [charge_eq, toll, Runtime.fare, longest, rest, fee] at path steps ⊢
    omega

/-- The code and the services of the example check every Taproot output. -/
theorem taproot_checks (l : c.Fits) (short : ∀ x ∈ c.items, x.length ≤ 10000) :
    TaprootTools permissions (library arena) arena.strict given c.start thread 0
      (c.things c.items.length) 32 inner fee 0x2000 24000 rest 0x1000 toll longest 160 := by
  have fits : longest ≤ 2 ^ 40 := by decide
  have bytes := things_bytes (c := c)
  have item (x : Multisig.Item) (mem : x ∈ c.things c.items.length) :
      x.bytes.length ≤ 10000 := by
    refine short _ ?_
    rw [← bytes]
    exact List.mem_reverse.mpr (List.mem_map_of_mem mem)
  exact {
    spends := linked l (by find_symbol code)
    build := taproot_tools l le_rfl le_rfl fits
    texts := (leaf_tools l le_rfl le_rfl fits).texts
    tree := tree_tools l le_rfl fits
    vector := by
      obtain ⟨read, mine, zero⟩ := (loop_image l).scalar
      have only : ∀ j < 1, Execute.vectorFlag + word j = Execute.vectorFlag := fun j lt => by
        obtain rfl : j = 0 := by omega
        exact BitVec.add_zero _
      have fits : Execute.vectorFlag.toNat + 1 ≤ 2 ^ 64 := Execute.vectorFlag.isLt
      exact ⟨⟨fits, fun j lt => (only j lt).symm ▸ read⟩, ⟨fits, fun j lt =>
        (only j lt).symm ▸ mine⟩, fun j lt => by
          obtain rfl : j = 0 := by change j < 1 at lt; omega
          exact (congrArg c.start (only 0 (by decide))).trans zero⟩
    leaf := leaf_code l le_rfl
    steady := Runtime.steady usable
    cached := fun m room => GoBump.strict_cached usable.1 (by
      have : 0 < arena.strict.charge 24 := by decide
      exact this.trans_le room)
    cache := .none Runtime.schnorr rfl
    null := fun h => h rfl
    bound := Low.held (a := thread + 16) (n := 8) (by unfold Low; decide)
    short := ⟨by decide, fun x mem => by
      have one := CompactSize.encode_length_le (UInt64.ofNat x.bytes.length)
      have two := item x mem
      rw [serializeScriptCode, List.length_append]
      change _ ≤ 2 ^ 20
      omega⟩
    small := ⟨fun x mem => (item x mem).trans_lt (by decide),
      by
      rw [bytes]
      exact witness_small l.items short⟩
    stack := by decide
    price := tap_price
    fees := fun x mem => fees_short (item x mem)
    rich := by
      rw [bytes]
      exact (Nat.le_add_right ..).trans (taproot_budget short) }

/-- The example meets every premise about the caller for a Taproot output. -/
theorem taproot_caller (l : c.Fits) (index : ctx.index = c.index)
    (outs : ctx.spentOutputs = c.outs) (paid : c.outs[c.index]? = some coin)
    (pk : c.pk = coin.scriptPubKey.code.val) (many : c.outs.length = c.body.inputs.val.length)
    (short : ∀ x ∈ c.items, x.length ≤ 10000) (small : depth ≤ 2 ^ 40)
    (room : k ≤ 8 * (7 * 2 ^ 40 - 2 ^ 23 - (6081 + 2 ^ 15))) :
    TaprootCaller permissions (library arena) live given respond arena.strict (seat depth) k
      c.start (fetching c flags ctx.amount.toBitVec link) root 0xc000 (word c.sig.length)
      (word c.sig.length) (word c.body.inputs.val.length) 0x4000 fetchBase Scene.record ctx
      (c.things c.items.length) 32 inner fee 0x2000 24000 rest 0x1000 toll longest 160 := by
  have wide := l.pk
  exact {
    taproot_checks l short with
    present := by
      change (0x9000 : Word) ≠ 0
      decide
    given := fun q new kind => by
      rw [index, outs]
      exact table_given l paid pk many
        ⟨by decide, by change _ ≤ 2 ^ 20; omega⟩ new
    later := fun _ _ _ _ _ _ _ ret _ => by
      obtain ⟨arrival, enough⟩ := sourced_arrival l small ret
      exact ⟨arrival, room.trans enough⟩ }

end BtcLean.Impl.ISA.RV64.Model
