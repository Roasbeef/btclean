import BtcLean.Impl.ISA.RV64.EngineWitnessCloneTransfer
import BtcLean.Impl.ISA.RV64.ExecuteClonePut

/-!
  # Publishing a copied input pointer

  Checked claims:
  * The active row reproduces the pointed-to source bytes.
  * The actual pointer store and reloads produce the next input test.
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

variable {n : Nat} {z w y : State} {space : TxCopy.Buffers permissions body}

/-- The copy is confined to this input's 96 bytes. -/
theorem CloneTransfer.frame (copy : CloneTransfer space i n z w) :
    Framed z.mem w.mem (TxCopy.inputRows + word (96 * n)) 96 := by
  rw [copy.mem]
  exact copyVerifier_span _ _ _ 12 12 le_rfl (by decide)

/-- All 96 source bytes are in the original readable transaction area. -/
theorem inputReadable (i : Nat) (small : n < 2 ^ 15) :
    Span permissions.readable (TxFixture.inputPtr i n) 96 := by
  apply readable
  unfold TxFixture.inputPtr
  split
  · decide
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  change (0x2800000 + _) % _ + 96 ≤ _
  rw [Nat.mod_eq_of_lt (by omega : 96 * n < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every transferred byte agrees with the row at the actual source pointer. -/
theorem CloneTransfer.bytes (entry : CloneAt body i method ptr code t c)
    (loop : CloneInput body i c.mem n z 0) (lt : n < body.inputs.val.length)
    (copy : CloneTransfer entry.space i n z w) (k : Nat) (hk : k < 96) :
    w.mem (TxCopy.inputRows + word (96 * n) + word k) =
      z.mem (readLE z.mem (z.regs 6 + word (8 * 0)) 8 + word k) := by
  rw [copy.mem, loop.slot entry lt]
  have small := lt.trans_le entry.tx.limits.inputs
  exact copiedByte (n := 12) (by decide)
    ((CloneInput.fresh small).1.avoid (inputReadable i small)) hk

/-- The local table length guards the actual publication. The checked
back edge increments both the source address and the input index. -/
theorem CloneTransfer.put (entry : CloneAt body i method ptr code t c)
    (loop : CloneInput body i c.mem n z 0) (lt : n < body.inputs.val.length)
    (copy : CloneTransfer entry.space i n z w) :
    ∃ y, CheckedTrace entry.space.inputs.grant w y ∧
      y.pc = btcdRV64ShallowCopyTxBase + 234 ∧ (y.regs 2 = cloneSP ∧ y.regs 27 = 0x6000) ∧
      y.regs 5 = readLE y.mem (cloneSP + 240) 8 ∧
      y.regs 6 = 0x1000000 + word (8 * (n + 1)) ∧
      (y.regs 7 = word body.inputs.val.length ∧ y.regs 8 = word body.inputs.val.length) ∧
      y.regs 9 = word (n + 1) ∧ y.regs 10 = TxCopy.inputRows ∧
      y.mem = storeLE 8 w.mem (TxCopy.inputTable + word (8 * n))
        (TxCopy.inputRows + word (96 * n)) := by
  obtain ⟨fresh, slot⟩ := CloneInput.fresh (lt.trans_le entry.tx.limits.inputs)
  have keep := loop.kept.trans (fresh.kept copy.frame)
  have img := entry.clone.after keep.kept
  have header := fresh.localFields copy.frame loop.fields
  have prev := CloneInput.prior entry.space
  have index := (cloneBounds (entry.tx.limits.inputs.trans (by decide)) lt).2
  obtain ⟨y, path, pc, sp, g, tx, src, count, len, j, base, mem⟩ :=
    clonePut (p := entry.space.inputs.grant) (r := w.regs) img.1 img.2.1 copy.caller.1
      ((readable (by decide)).mono prev.2.1) (by decide)
      (by rw [copy.cursor, header.count]; exact index)
      ⟨by decide, (readable (by decide)).mono prev.2.1⟩ (keep.disabled entry)
      (by rw [copy.cursor, header.inputs, cloneAddress])
      (CloneInput.access entry.space lt i).2.2.2.1 slot.textGap
  rw [← copy.pc] at path
  rw [copy.source, cloneNext] at src
  rw [copy.pointer] at mem
  refine ⟨y, path, pc, ⟨sp, g.trans copy.caller.2⟩, tx, src, ⟨count.trans copy.counts.1,
    len.trans copy.counts.2⟩, ?_, base.trans copy.base, mem⟩
  rw [j, copy.cursor, word, word, BitVec.ofNat_add]
  rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
