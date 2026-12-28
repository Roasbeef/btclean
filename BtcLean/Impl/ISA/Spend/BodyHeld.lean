import BtcLean.Impl.ISA.Spend.BodyFull
import BtcLean.Impl.ISA.Spend.TxView

/-!
  # The byte ranges of the example transaction

  The example memories place the header of a transaction at one address and
  all its records in fixed regions. This module gives the ranges and the
  capacities that the proofs about btcd's signature hash ask for.

  Checked claims:
  * All records and scripts lie in the three regions of the layout.
  * Every script has a sufficient capacity.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Full Aligned count entry)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The addresses of the records, the tables and the scripts. -/
def Held (a : Nat) : Prop :=
  (0x4000 ≤ a ∧ a < 0x4060) ∨ (0xc000 ≤ a ∧ a < 0xf000) ∨ (0x1000000 ≤ a ∧ a < 0x4000000)

variable {P : Word → Prop} {m : Memory} {base : Word} {i : Nat} {body : TxBody}

private theorem span {a : Word} {n : Nat} (fits : a.toNat + n ≤ 2 ^ 64)
    (inner : ∀ j, j < n → Held (a.toNat + j)) (all : ∀ x : Word, Held x.toNat → P x) :
    Span P a n := by
  refine ⟨fits, fun j hj => all _ ?_⟩
  have pos : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [pos]
  exact inner j hj

private theorem at_word (k : Nat) (small : k < 2 ^ 32) {b : Nat} (low : b < 2 ^ 32) :
    (BitVec.ofNat 64 b + word k).toNat = b + k := by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A script in a pool ends inside the pool. -/
private theorem pooled (xs : List (List UInt8)) (j : Nat) (lt : j < xs.length) :
    (xs.take j).flatten.length + xs[j].length ≤ (xs.map List.length).sum := by
  rw [← List.length_flatten]
  conv => rhs; rw [← List.take_append_drop j xs]
  rw [List.flatten_append, List.drop_eq_getElem_cons lt, List.flatten_cons]
  simp only [List.length_append]
  omega

/-- The place of an input record. -/
theorem BodyAt.input_place (seen : BodyAt m base i body) (j : Nat)
    (lt : j < body.inputs.val.length) :
    (inputPtr i j).toNat = 0x4000 ∨
      0x2800000 ≤ (inputPtr i j).toNat ∧ (inputPtr i j).toNat + 96 ≤ 0x2c00000 := by
  have few := seen.limits.inputs
  unfold inputPtr
  split
  · exact .inl rfl
  have eq := at_word (b := 0x2800000) (96 * j) (by omega) (by decide)
  rw [show (0x2800000 : Word) = BitVec.ofNat 64 0x2800000 from rfl, eq]
  omega

/-- The place of an output record. -/
theorem BodyAt.output_place (seen : BodyAt m base i body) (j : Nat)
    (lt : j < body.outputs.val.length) :
    0x2c00000 ≤ (outputPtr j).toNat ∧ (outputPtr j).toNat + 32 ≤ 0x3000000 := by
  have few := seen.limits.outputs
  unfold outputPtr
  have eq := at_word (b := 0x2c00000) (32 * j) (by omega) (by decide)
  rw [show (0x2c00000 : Word) = BitVec.ofNat 64 0x2c00000 from rfl, eq]
  omega

/-- The place of an unlocking script. -/
theorem BodyAt.unlock_place (seen : BodyAt m base i body)
    (small : (body.inputs.val[i]'seen.valid).scriptSig.code.val.length ≤ 10000) (j : Nat)
    (lt : j < body.inputs.val.length) :
    (inputScript body i j).toNat = 0xc000 ∧ body.inputs.val[j].scriptSig.code.val.length ≤ 10000 ∨
      0x3000000 ≤ (inputScript body i j).toNat ∧ (inputScript body i j).toNat +
        body.inputs.val[j].scriptSig.code.val.length ≤ 0x3200000 := by
  have few := seen.limits.unlocking
  unfold inputScript
  split
  · subst j
    exact .inl ⟨rfl, small⟩
  have part := pooled (body.inputs.val.map fun x => x.scriptSig.code.val) j (by simpa using lt)
  simp only [List.getElem_map, List.map_map, Function.comp_def] at part
  unfold scriptPtr
  rw [show (0x3000000 : Word) = BitVec.ofNat 64 0x3000000 from rfl,
    at_word _ (by omega) (by decide)]
  omega

/-- The place of a locking script. -/
theorem BodyAt.lock_place (seen : BodyAt m base i body) (j : Nat)
    (lt : j < body.outputs.val.length) :
    0x3200000 ≤ (outputScript body j).toNat ∧ (outputScript body j).toNat +
      body.outputs.val[j].scriptPubKey.code.val.length ≤ 0x4000000 := by
  have few := seen.limits.locking
  have part := pooled (body.outputs.val.map fun x => x.scriptPubKey.code.val) j (by simpa using lt)
  simp only [List.getElem_map, List.map_map, Function.comp_def] at part
  unfold outputScript scriptPtr
  rw [show (0x3200000 : Word) = BitVec.ofNat 64 0x3200000 from rfl,
    at_word _ (by omega) (by decide)]
  omega

/-- The two counts and the entries of the two tables. -/
theorem BodyAt.tables (seen : BodyAt m base i body) :
    (count m (base + 8) = body.inputs.val.length ∧ count m (base + 32) =
      body.outputs.val.length) ∧ (∀ j < body.inputs.val.length,
        entry m (base + 8) j = inputPtr i j) ∧
      ∀ j < body.outputs.val.length, entry m (base + 32) j = outputPtr j := by
  have few := seen.limits.inputs
  have some' := seen.limits.outputs
  refine ⟨⟨?_, ?_⟩, fun j lt => ?_, fun j lt => ?_⟩
  · rw [count, seen.ins.2.1, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [count, seen.outs.2.1, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [entry, seen.ins.1]
    exact (seen.input j lt).1
  rw [entry, seen.outs.1]
  exact (seen.output j lt).1

/-- The headers of the scripts. -/
theorem BodyAt.sizes (seen : BodyAt m base i body) :
    (∀ j (lt : j < body.inputs.val.length), readLE m (inputPtr i j + 40) 8 = inputScript body i j ∧
      count m (inputPtr i j + 40) = body.inputs.val[j].scriptSig.code.val.length ∧
      (readLE m (inputPtr i j + 56) 8).toNat = body.inputs.val[j].scriptSig.code.val.length) ∧
    ∀ j (lt : j < body.outputs.val.length), readLE m (outputPtr j + 8) 8 = outputScript body j ∧
      count m (outputPtr j + 8) = body.outputs.val[j].scriptPubKey.code.val.length ∧
      (readLE m (outputPtr j + 24) 8).toNat = body.outputs.val[j].scriptPubKey.code.val.length := by
  refine ⟨fun j lt => ?_, fun j lt => ?_⟩
  · obtain ⟨-, record, -⟩ := seen.input j lt
    obtain ⟨-, -, ⟨ptr, len, cap⟩, -⟩ := record
    have bound := body.inputs.val[j].scriptSig.code.property
    rw [BitVec.add_assoc] at cap
    refine ⟨ptr, ?_, ?_⟩
    · rw [count, len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    rw [show (56 : Word) = 40 + 16 by decide, cap, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound]
  obtain ⟨-, record, -⟩ := seen.output j lt
  obtain ⟨-, ptr, len, cap⟩ := record
  have bound := body.outputs.val[j].scriptPubKey.code.property
  rw [BitVec.add_assoc] at cap
  refine ⟨ptr, ?_, ?_⟩
  · rw [count, len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  rw [show (24 : Word) = 8 + 16 by decide, cap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

/-- Every byte that a walk over the transaction reads lies in the header or in
the regions of the layout. -/
theorem BodyAt.spans (seen : BodyAt m base i body)
    (small : (body.inputs.val[i]'seen.valid).scriptSig.code.val.length ≤ 10000)
    (header : Span P base 64) (all : ∀ x : Word, Held x.toNat → P x) : Spans P m base := by
  obtain ⟨⟨ins, outs⟩, input, output⟩ := seen.tables
  obtain ⟨unlock, lock⟩ := seen.sizes
  have few := seen.limits.inputs
  have some' := seen.limits.outputs
  refine ⟨header, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ins, seen.ins.1]
    exact span (by change 0x1000000 + _ ≤ _; omega) (fun j hj => .inr (.inr (by
      change 0x1000000 ≤ 0x1000000 + j ∧ 0x1000000 + j < 0x4000000; omega))) all
  · rw [outs, seen.outs.1]
    exact span (by change 0x2000000 + _ ≤ _; omega) (fun j hj => .inr (.inr (by
      change 0x1000000 ≤ 0x2000000 + j ∧ 0x2000000 + j < 0x4000000; omega))) all
  · intro j lt
    rw [ins] at lt
    rw [input j lt]
    have place := seen.input_place j lt
    exact span (by omega) (fun k hk => by unfold Held; omega) all
  · intro j lt
    rw [outs] at lt
    rw [output j lt]
    have place := seen.output_place j lt
    exact span (by omega) (fun k hk => by unfold Held; omega) all
  · intro j lt
    rw [ins] at lt
    rw [input j lt, (unlock j lt).1, (unlock j lt).2.1]
    have place := seen.unlock_place small j lt
    exact span (by omega) (fun k hk => by unfold Held; omega) all
  intro j lt
  rw [outs] at lt
  rw [output j lt, (lock j lt).1, (lock j lt).2.1]
  have place := seen.lock_place j lt
  exact span (by omega) (fun k hk => by unfold Held; omega) all

/-- Each capacity is the length of its script. -/
theorem BodyAt.full (seen : BodyAt m base i body) : Full m base := by
  obtain ⟨⟨ins, outs⟩, input, output⟩ := seen.tables
  obtain ⟨unlock, lock⟩ := seen.sizes
  refine ⟨fun j lt => ?_, fun j lt => ?_⟩
  · rw [ins] at lt
    rw [input j lt, (unlock j lt).2.1, (unlock j lt).2.2]
    have few := seen.limits.unlocking
    have part := pooled (body.inputs.val.map fun x => x.scriptSig.code.val) j (by simpa using lt)
    simp only [List.getElem_map, List.map_map, Function.comp_def] at part
    exact ⟨le_rfl, by omega⟩
  rw [outs] at lt
  rw [output j lt, (lock j lt).2.1, (lock j lt).2.2]
  have place := seen.lock_place j lt
  exact ⟨le_rfl, by omega⟩

/-- The tables and the records are aligned. -/
theorem BodyAt.aligned (seen : BodyAt m base i body) (lined : base.toNat % 8 = 0) :
    Aligned m base := by
  obtain ⟨⟨ins, outs⟩, input, output⟩ := seen.tables
  have few := seen.limits.inputs
  have some' := seen.limits.outputs
  refine ⟨lined, by rw [seen.ins.1]; decide, by rw [seen.outs.1]; decide, fun j lt => ?_,
    fun j lt => ?_⟩
  · rw [ins] at lt
    rw [input j lt, inputPtr]
    split
    · decide
    rw [show (0x2800000 : Word) = BitVec.ofNat 64 0x2800000 from rfl,
      at_word _ (by omega) (by decide)]
    omega
  rw [outs] at lt
  rw [output j lt, outputPtr, show (0x2c00000 : Word) = BitVec.ofNat 64 0x2c00000 from rfl,
    at_word _ (by omega) (by decide)]
  omega

end BtcLean.Impl.ISA.Spend.TxFixture
