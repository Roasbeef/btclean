import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBlankData

/-!
  # The prefix of blank outputs for in-range SINGLE

  Checked claims:
  * Both real length tests pass at each position before the selected index.
  * Exactly that many rows are blanked and the indexed output is retained.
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

open BtcLean.Script.Sighash

variable {n : Nat} {y z w : State}

/-- A strict prefix index names a granted output, and both pointer
reads come from the same copied table slot during the iteration. -/
theorem SigningState.blank (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (single : isSingle method.toUInt32) (valid : i < body.outputs.val.length)
    (work : SigningState body i method ptr code.length z 0 n w)
    (pc : w.pc = btcdRV64CalcSignatureHashBase + 614) (idx : w.regs 5 = word n)
    (lt : n < i) :
    ∃ b, CheckedTrace entry.space.outputs.grant w b ∧
      SigningState body i method ptr code.length z 0 (n + 1) b ∧
      b.pc = btcdRV64CalcSignatureHashBase + 614 ∧ b.regs 5 = word (n + 1) := by
  have img := entry.signing.after (copied.kept.kept.trans work.frame.kept)
  have bound := valid.trans_le entry.tx.limits.outputs
  have len : TxCopy.outputCount i body.outputs.val.length method.toUInt32 = i + 1 := by
    simp [TxCopy.outputCount, signingNotNone single, single]
  have count : readLE w.mem (signingSP + 112) 8 = word (i + 1) := by
    rw [← len]
    exact work.header.outputs.1
  have table := work.header.outputs.2 (by rw [len]; omega)
  obtain ⟨access, write, safe⟩ := blankAccess entry.space (lt.trans valid)
  have fresh := (CloneOutput.fresh (lt.trans bound)).1
  have read : Span entry.space.outputs.grant.readable signingSP 296 :=
    (readable (by decide)).mono (CloneOutput.prior entry.space).2.1
  have barrier : DataAccess entry.space.outputs.grant.readable btcdRV64Barrier 4 :=
    ⟨by decide, (readable (by decide)).mono (CloneOutput.prior entry.space).2.1⟩
  obtain ⟨b, path, dest, sp, inc, pick, thread, mem⟩ :=
    signingBlankStep (p := entry.space.outputs.grant) (r := w.regs)
      img.1 img.2.1 work.caller.1 read (by decide)
      (by rw [idx, count]; exact (cloneBounds bound (Nat.lt_succ_of_lt lt)).2)
      (by rw [table, idx, BitVec.add_comm, cloneAddress]) access
      (work.data.2.slot n (lt.trans valid)) write fresh.2.2
      (by rw [idx, work.selected]; exact (cloneBounds bound.le lt).1)
      (fresh.avoid (readable (by decide +kernel))) (fresh.avoid (readable (by decide)))
      safe barrier (work.frame.disabled entry copied) (fresh.avoid (readable (by decide)))
  rw [← pc] at path
  have change : Framed w.mem b.mem (TxCopy.outputRow n) 32 := by
    rw [mem]
    exact blankRow_frame
  refine ⟨b, path, ⟨⟨sp, thread.trans work.caller.2⟩, pick.trans work.selected,
    work.header.array fresh change, ?_, work.frame.trans (.array fresh change)⟩, dest, ?_⟩
  · rw [mem]
    exact work.data.blank (lt.trans valid)
  rw [inc, idx, word, word, BitVec.ofNat_add]
  rfl

/-- The decreasing distance to the selected output bounds the checked
blanking loop, including an empty prefix when the selected index is zero. -/
theorem SigningState.blanks (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (single : isSingle method.toUInt32) (valid : i < body.outputs.val.length)
    {n : Nat} {w : State} (work : SigningState body i method ptr code.length z 0 n w)
    (pc : w.pc = btcdRV64CalcSignatureHashBase + 614) (idx : w.regs 5 = word n)
    (le : n ≤ i) :
    ∃ b, CheckedTrace entry.space.outputs.grant w b ∧
      SigningState body i method ptr code.length z 0 i b ∧
      b.pc = btcdRV64CalcSignatureHashBase + 614 ∧ b.regs 5 = word i := by
  by_cases eq : n = i
  · subst n
    exact ⟨w, .refl, work, pc, idx⟩
  have lt := lt_of_le_of_ne le eq
  obtain ⟨u, path, more, loc, next⟩ := work.blank entry copied single valid pc idx lt
  obtain ⟨b, last, full⟩ := more.blanks entry copied single valid loc next lt
  exact ⟨b, path.trans last, full⟩
termination_by i - n

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
