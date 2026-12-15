import BtcLean.Impl.ISA.X86.EngineWitnessClonePublish

/-!
  # Completing the x86-64 input loop

  Checked claims:
  * Each checked iteration publishes one record and re-enters the test.
  * The final index equals the measured input count.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {w : State} {space : TxCopy.Buffers permissions body}

/-- The local length check and the second barrier read admit
the pointer store, extending the prefix and advancing the cursor. -/
theorem CloneTransfer.put (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneInput body i a b n z)
    (lt : n < body.inputs.val.length) (copy : CloneTransfer entry.space i n z w) :
    ∃ y, CheckedTrace entry.space.inputs.grant w y ∧ CloneInput body i a b (n + 1) y := by
  obtain ⟨row, slot⟩ := CloneInput.fresh (lt.trans_le entry.tx.limits.inputs)
  have keep := loop.kept.trans (row.kept copy.frame)
  have fields := row.localFields copy.frame loop.fields
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept keep)
  obtain ⟨sp, bp, gor, tls, lo, hi⟩ := copy.caller
  obtain ⟨top, saved, thread, fs, low, high⟩ := loop.caller
  obtain ⟨ax, cx, dx, si, di, count⟩ := copy.args
  have prior := CloneInput.prior entry.space
  have test := (cloneBounds (entry.tx.limits.inputs.trans (by decide)) lt).2
  have addr : readLE w.mem (cloneSP + 144) 8 + 8 * w.regs 1 =
      TxCopy.inputTable + word (8 * n) := by
    rw [fields.inputs, cx, loop.cursor, word, word, BitVec.ofNat_mul]
    rfl
  obtain ⟨_, y, path, pc, rsp, rbp, g, seg, l, h, base, index, tx, src, len, cap, mem⟩ :=
    clonePut (p := entry.space.inputs.grant) (r := w.regs) (f := w.flags) (fs := w.fsBase)
      image ex (sp.trans top) (cloneRead prior (by decide))
      (by rw [cx, loop.cursor, fields.count]; exact test)
      (cloneRead prior (by decide)) (start.disabled entry keep) addr
      (CloneInput.access entry.space lt).1
  rw [← copy.pc] at path
  rw [copy.pointer] at mem
  have store : Framed w.mem y.mem (TxCopy.inputTable + word (8 * n)) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store ..
  refine ⟨y, path, pc, ⟨rsp.trans (sp.trans top), rbp.trans (bp.trans saved),
    g.trans (gor.trans thread), seg.trans (tls.trans fs), l.trans (lo.trans low),
    h.trans (hi.trans high)⟩,
    ⟨tx.trans (dx.trans loop.origin.1), src.trans (si.trans loop.origin.2)⟩,
    ⟨len.trans (di.trans loop.counts.1), cap.trans (count.trans loop.counts.2)⟩, ?_,
    base.trans (ax.trans loop.dest), lt, copy.publish entry start loop lt mem,
    slot.localFields store fields, keep.trans (slot.kept store)⟩
  rw [index, cx, loop.cursor, word, word, BitVec.ofNat_add]
  rfl

/-- Starting at any checked prefix, the helper copies the remaining
inputs in order and reaches the length test with exactly the full count. -/
theorem CloneInput.complete (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    {n : Nat} {z : State} (loop : CloneInput body i a b n z) :
    ∃ y, CheckedTrace entry.space.inputs.grant z y ∧
      CloneInput body i a b body.inputs.val.length y := by
  by_cases done : n = body.inputs.val.length
  · subst n
    exact ⟨z, .refl, loop⟩
  have lt := lt_of_le_of_ne loop.bound done
  obtain ⟨w, copy⟩ := loop.transfer entry start lt
  obtain ⟨next, step, more⟩ := copy.put entry start loop lt
  obtain ⟨y, rest, full⟩ := more.complete entry start
  exact ⟨y, copy.trace.trans (step.trans rest), full⟩
termination_by body.inputs.val.length - n

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
