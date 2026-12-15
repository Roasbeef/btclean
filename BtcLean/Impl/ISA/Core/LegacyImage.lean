import BtcLean.Impl.ISA.Core.LegacyBody

/-!
  # Recovering the Core legacy inputs after machine execution

  The caller owns the fields after the virtual table and the
  transaction storage. Preserving those bytes suffices even when
  the machine writes to the stack, status word and runtime heap.

  Checked claims:
  * All serialized fields and script buffers lie in the caller's two regions.
  * Keeping those regions preserves the entire legacy projection.
  * Block weight supplies every size bound for an actual selected input.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

open Tokenizer (Keeps)

/-- The checker tail and the reserved transaction area exclude the
loader's function pointer and all stack and allocator writes. -/
def region (a : Word) : Prop :=
  (0x4808 ≤ a.toNat ∧ a.toNat < 0x4828) ∨
    (0x2400000 ≤ a.toNat ∧ a.toNat < 0x3500000)

/-- Install the checker and legacy projection in otherwise empty memory. -/
def image (body : TxBody) (i : Nat) (coin : Coin) : Memory :=
  Segment.load (parts body i coin)

variable {m : Memory} {body : TxBody} {i : Nat} {coin : Coin}

private theorem location (limits : Spend.TxLimits body) {seg : Segment}
    (mem : seg ∈ parts body i coin) :
    (0x4808 ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ 0x4828) ∨
    (0x2400000 ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ 0x3500000) := by
  have ni := limits.inputs
  have no := limits.outputs
  have si := (unlockingFits limits).2
  have so := (lockingFits limits).2
  simp only [parts, arguments, header, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  rcases mem with ((rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl) <;>
    simp only [checker, transaction, Segment.field, field32, inputs, outputs,
      array, Spend.TxFixture.pool, Segment.image, List.size_toArray, List.length_map,
      BitVec.toNat_add, literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd] <;> omega

/-- Every byte of every listed segment belongs to the two reserved intervals. -/
theorem inRegion (limits : Spend.TxLimits body) {seg : Segment}
    (mem : seg ∈ parts body i coin) (k : Nat) (hk : k < seg.size) :
    region (seg.start + word k) := by
  have inside := location limits mem
  unfold region
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Preserving the caller's two regions recovers every listed byte. -/
theorem kept (limits : Spend.TxLimits body) (h : Keeps region (image body i coin) m) :
    Installed m (parts body i coin) := by
  intro seg mem k hk
  exact (h _ (inRegion limits mem k hk)).trans
    (Segment.installed (ordered limits i coin) mem k hk)

/-- A preserved concrete caller supplies every legacy field and the
original checker for any selected input within the layout bounds. -/
theorem fields {input : TxIn} (limits : Spend.TxLimits body)
    (selected : body.inputs.val[i]? = some input) (h : Keeps region (image body i coin) m) :
    CheckerFields m checker transaction i coin.output.value.toBitVec ∧ BodyAt m body := by
  have all := kept limits h
  have args : Installed m (arguments i coin) :=
    fun seg mem => all seg (List.mem_append_left _ (List.mem_append_left _ mem))
  exact ⟨checkerFields args (indexFits limits selected), bodyAt all limits⟩

/-- Every selected transaction input in a weight-bounded block gives
a concrete checker with the amount of the corresponding spent coin,
and a transaction with its full legacy fields. -/
theorem fields_of_weight {b : Block} {tx : Tx} {input : TxIn} {coins : List Coin}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) :
    ∃ coin, coins[i]? = some coin ∧ ∀ m, Keeps region (image tx.body i coin) m →
      CheckerFields m checker transaction i coin.output.value.toBitVec ∧ BodyAt m tx.body := by
  have valid : i < coins.length := by
    rw [orderedCoins]
    exact (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨coins[i], List.getElem?_eq_getElem valid, fun _ keep =>
    fields (Spend.TxLimits.of_weight weight member) selected keep⟩

end BtcLean.Impl.ISA.Core.Legacy
