import BtcLean.Impl.ISA.RV64.EngineWitnessCloneBack

/-!
  # Induction over the copied input prefix

  Checked claims:
  * A checked trip through the loop publishes the next original
    record and retains every previous table and row byte.
  * The loop reaches its own bound with all records in order.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {n : Nat} {z : State}

/-- A checked row transfer and pointer publication extend the copied prefix
by one input without changing the two counts, the local header or the caller. -/
theorem CloneInput.step (entry : CloneAt body i method ptr code t c)
    (loop : CloneInput body i c.mem n z 0) (lt : n < body.inputs.val.length) :
    ∃ y, CheckedTrace entry.space.inputs.grant z y ∧ CloneInput body i c.mem (n + 1) y 0 := by
  obtain ⟨w, copy⟩ := loop.transfer entry lt
  obtain ⟨y, path, test, caller, tx, src, counts, j, base, mem⟩ := copy.put entry loop lt
  obtain ⟨row, slot⟩ := CloneInput.fresh (lt.trans_le entry.tx.limits.inputs)
  have store : Framed w.mem y.mem (TxCopy.inputTable + word (8 * n)) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store ..
  have held {addr : Word} (old : addr.toNat + 8 ≤ 0x4070000) :
      readLE y.mem addr 8 = readLE z.mem addr 8 :=
    (store _ _ (slot.avoid (readable old))).trans (copy.frame _ _ (row.avoid (readable old)))
  refine ⟨y, copy.trace.trans path, test, caller,
    ⟨tx.trans ((held (by decide)).trans loop.pointers.2), by simpa [word] using src⟩,
    counts, j, base, lt, loop.publish entry lt copy.frame (copy.bytes entry loop lt) store ?_,
    slot.localFields store (row.localFields copy.frame loop.fields),
    ⟨(held (by decide)).trans loop.lengths.1, (held (by decide)).trans loop.lengths.2⟩,
    ⟨(held (by decide)).trans loop.pointers.1, (held (by decide)).trans loop.pointers.2⟩,
    (held (by decide)).trans loop.link, loop.kept.trans
      ((row.kept copy.frame).trans (slot.kept store))⟩
  rw [mem, Scan.read_eight]

/-- Starting at any prefix, the checked input loop publishes exactly the
remaining original inputs and reaches the terminal test. -/
theorem CloneInput.complete (entry : CloneAt body i method ptr code t c)
    {n : Nat} {z : State}
    (loop : CloneInput body i c.mem n z 0) :
    ∃ y, CheckedTrace entry.space.inputs.grant z y ∧
      CloneInput body i c.mem body.inputs.val.length y 0 := by
  by_cases done : n = body.inputs.val.length
  · subst n
    exact ⟨z, .refl, loop⟩
  have lt := lt_of_le_of_ne loop.bound done
  obtain ⟨x, step, more⟩ := loop.step entry lt
  obtain ⟨y, rest, full⟩ := more.complete entry
  exact ⟨y, step.trans rest, full⟩
termination_by body.inputs.val.length - n

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
