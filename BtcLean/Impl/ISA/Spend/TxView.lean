import BtcLean.Impl.ISA.Spend.TxLayout

/-!
  # The complete in-memory legacy btcd transaction

  The body header has eight words. Copying this header into the engine
  preserves every nested address. All record and script bytes are in
  the same memory as the copy. Each witness slice is nil in this
  stripped transaction projection.

  Checked claims:
  * Copying the eight header words transfers the whole transaction view.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The constructor sees the supplied transaction, including every nested record and
script byte. The 32-bit version and lock time have zeroed padding. -/
structure BodyAt (m : Memory) (base : Word) (i : Nat) (body : TxBody) : Prop where
  /-- The selected index refers to an input in this transaction. -/
  valid : i < body.inputs.val.length
  /-- All record counts and combined byte lengths fit the physical regions. -/
  limits : TxLimits body
  /-- The first word carries the exact version bits. -/
  version : readLE m base 8 = body.version.toBitVec.zeroExtend 64
  /-- The input slice refers to this transaction's pointer table. -/
  ins : TxRecord.ScriptAt m (base + 8) 0x1000000 body.inputs.val.length
  /-- The output slice refers to this transaction's pointer table. -/
  outs : TxRecord.ScriptAt m (base + 32) 0x2000000 body.outputs.val.length
  /-- The last word carries the exact lock time bits. -/
  lockTime : readLE m (base + 56) 8 = body.lockTime.toBitVec.zeroExtend 64
  /-- Each input slot reaches the correct outpoint, sequence and unlocking script. -/
  input : ∀ j (hj : j < body.inputs.val.length),
    readLE m (0x1000000 + word (8 * j)) 8 = inputPtr i j ∧
    TxRecord.InputAt m (inputPtr i j) (inputScript body i j) body.inputs.val[j] ∧
    ∀ k (hk : k < body.inputs.val[j].scriptSig.code.val.length),
      m (inputScript body i j + word k) = body.inputs.val[j].scriptSig.code.val[k].toBitVec
  /-- Each output slot reaches the correct amount and locking script. -/
  output : ∀ j (hj : j < body.outputs.val.length),
    readLE m (0x2000000 + word (8 * j)) 8 = outputPtr j ∧
    TxRecord.OutputAt m (outputPtr j) (outputScript body j) body.outputs.val[j] ∧
    ∀ k (hk : k < body.outputs.val[j].scriptPubKey.code.val.length),
      m (outputScript body j + word k) = body.outputs.val[j].scriptPubKey.code.val[k].toBitVec

/-- The engine's copy of all eight words has the same transaction and nested data. -/
theorem BodyAt.moved {m : Memory} {base target : Word} {i : Nat} {body : TxBody}
    (seen : BodyAt m base i body)
    (words : ∀ j, j < 8 →
      readLE m (target + word (8 * j)) 8 = readLE m (base + word (8 * j)) 8) :
    BodyAt m target i body := by
  refine ⟨seen.valid, seen.limits, ?_, ?_, ?_, ?_, seen.input, seen.output⟩
  · have eq := words 0 (by decide)
    change readLE m (target + 0#64) 8 = readLE m (base + 0#64) 8 at eq
    rw [BitVec.add_zero, BitVec.add_zero] at eq
    exact eq.trans seen.version
  · have h := seen.ins
    simp only [TxRecord.ScriptAt, BitVec.add_assoc] at h ⊢
    exact ⟨(words 1 (by decide)).trans h.1, (words 2 (by decide)).trans h.2.1,
      (words 3 (by decide)).trans h.2.2⟩
  · have h := seen.outs
    simp only [TxRecord.ScriptAt, BitVec.add_assoc] at h ⊢
    exact ⟨(words 4 (by decide)).trans h.1, (words 5 (by decide)).trans h.2.1,
      (words 6 (by decide)).trans h.2.2⟩
  · exact (words 7 (by decide)).trans seen.lockTime

end BtcLean.Impl.ISA.Spend.TxFixture
