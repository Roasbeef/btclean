import BtcLean.Impl.ISA.Core.LegacyRead

/-!
  # The shared Core legacy transaction image

  The checker, transaction header, vectors and script buffers are
  disjoint. The transaction starts above the RV64 interrupt controller.
  All of its data end before the first runtime allocation. Both
  targets use this same legacy projection of the transaction body.

  Checked claims:
  * The stripped transaction limits bound the size of both script pools.
  * The checker and all transaction segments are ordered without wraparound.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

open Spend.TxFixture (pool)

/-- ScriptSig payloads in original input order. -/
def unlocking (body : TxBody) : List (List UInt8) :=
  body.inputs.val.map fun x => x.scriptSig.code.val

/-- ScriptPubKey payloads in original output order. -/
def locking (body : TxBody) : List (List UInt8) :=
  body.outputs.val.map fun x => x.scriptPubKey.code.val

/-- The two vector headers precede the version and lock time. The
end and allocation limit agree for each tightly packed vector. -/
def header (body : TxBody) : List Segment :=
  let inEnd := entry 0x2500000 104 body.inputs.val.length
  let outEnd := entry 0x2900000 40 body.outputs.val.length
  [.field transaction 0x2500000, .field (transaction + 8) inEnd,
   .field (transaction + 16) inEnd, .field (transaction + 24) 0x2900000,
   .field (transaction + 32) outEnd, .field (transaction + 40) outEnd,
   field32 (transaction + 48) (body.version.toBitVec.zeroExtend 64),
   field32 (transaction + 52) (body.lockTime.toBitVec.zeroExtend 64)]

/-- Each input points into the first script pool. -/
def inputs (body : TxBody) : Segment :=
  array 0x2500000 104 body.inputs.val fun i => inputByte (dataAt 0x2e00000 (unlocking body) i)

/-- Each output points into the second script pool. -/
def outputs (body : TxBody) : Segment :=
  array 0x2900000 40 body.outputs.val fun i => outputByte (dataAt 0x3000000 (locking body) i)

/-- The caller supplies both vectors and the entire backing store of
their external script objects. -/
def parts (body : TxBody) (i : Nat) (coin : Coin) : List Segment :=
  arguments i coin ++ header body ++ [inputs body, outputs body,
    pool 0x2e00000 (buffers (unlocking body)), pool 0x3000000 (buffers (locking body))]

variable {body : TxBody}

/-- All original input scripts occupy at most one MiB, and their
allocated buffers fit in two MiB. -/
theorem unlockingFits (limits : Spend.TxLimits body) :
    (unlocking body).flatten.length ≤ 2 ^ 20 ∧
    (buffers (unlocking body)).flatten.length ≤ 2 ^ 21 := by
  have size : (unlocking body).flatten.length ≤ 2 ^ 20 := by
    simpa only [unlocking, List.length_flatten, List.map_map, Function.comp_def]
      using limits.unlocking
  refine ⟨size, ?_⟩
  apply (buffers_length _).trans
  rw [show (unlocking body).length = body.inputs.val.length by
    simp [unlocking]]
  have := limits.inputs
  omega

/-- All original output scripts occupy at most one MiB, and their
allocated buffers fit in five MiB. -/
theorem lockingFits (limits : Spend.TxLimits body) :
    (locking body).flatten.length ≤ 2 ^ 20 ∧
    (buffers (locking body)).flatten.length ≤ 5 * 2 ^ 20 := by
  have size : (locking body).flatten.length ≤ 2 ^ 20 := by
    simpa only [locking, List.length_flatten, List.map_map, Function.comp_def]
      using limits.locking
  refine ⟨size, ?_⟩
  apply (buffers_length _).trans
  rw [show (locking body).length = body.outputs.val.length by
    simp [locking]]
  have := limits.outputs
  omega

/-- The checker, header, arrays and script pools fit in order under
the stripped transaction bounds. -/
theorem ordered (limits : Spend.TxLimits body) (i : Nat) (coin : Coin) :
    Segment.ordered 0 (parts body i coin) = true := by
  have ni := limits.inputs
  have no := limits.outputs
  have si := (unlockingFits limits).2
  have so := (lockingFits limits).2
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [parts, arguments, checker, transaction, header, List.cons_append, List.nil_append,
    Segment.ordered, Bool.and_eq_true, decide_eq_true_eq, Segment.field, field32, inputs,
    outputs, array, pool, Segment.image, List.size_toArray, List.length_map, BitVec.toNat_add,
    literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | trivial | omega

end BtcLean.Impl.ISA.Core.Legacy
