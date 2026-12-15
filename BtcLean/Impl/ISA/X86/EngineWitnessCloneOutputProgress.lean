import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutputPrefix

/-!
  # Completing the x86-64 output loop

  Checked claims:
  * Each checked iteration publishes one record and re-enters the test.
  * The final index equals the measured output count.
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
the pointer store, extending the prefix and advancing CX from R12. -/
theorem OutputMove.put (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (loop : CloneOutput body i a b n z)
    (lt : n < body.outputs.val.length) (copy : OutputMove entry.space n z w) :
    ∃ y, CheckedTrace entry.space.outputs.grant w y ∧ CloneOutput body i a b (n + 1) y := by
  obtain ⟨row, slot⟩ := CloneOutput.fresh (lt.trans_le entry.tx.limits.outputs)
  have keep := loop.kept.trans (row.kept copy.frame)
  have fields := row.localFields copy.frame loop.fields
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept keep)
  obtain ⟨sp, bp, gor, tls, lo, hi⟩ := copy.caller
  obtain ⟨top, saved, thread, fs, low, high⟩ := loop.caller
  obtain ⟨ax, cx, dx, si, di⟩ := copy.args
  have prior := CloneOutput.prior entry.space
  have test := (cloneBounds entry.tx.limits.outputs lt).2
  have addr : readLE w.mem (cloneSP + 168) 8 + 8 * w.regs 12 =
      TxCopy.outputTable + word (8 * n) := by
    rw [fields.outputs, CloneArray.address, ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt lt)),
      cx, loop.cursor, word, word, BitVec.ofNat_mul]
    rfl
  obtain ⟨_, y, path, pc, rsp, rbp, g, seg, l, h, base, index, len, src, cap, _, mem⟩ :=
    cloneOutputPut (p := entry.space.outputs.grant) (r := w.regs) (f := w.flags) (fs := w.fsBase)
      image ex (sp.trans top) (cloneRead prior (by decide))
      (by rw [cx, loop.cursor, fields.length]; exact test)
      (cloneRead prior (by decide)) (start.disabled entry keep) addr
      (CloneOutput.access entry.space lt).1
  rw [← copy.pc] at path
  rw [copy.pointer] at mem
  have store : Framed w.mem y.mem (TxCopy.outputTable + word (8 * n)) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store ..
  refine ⟨y, path, pc, ⟨rsp.trans (sp.trans top), rbp.trans (bp.trans saved),
    g.trans (gor.trans thread), seg.trans (tls.trans fs), l.trans (lo.trans low),
    h.trans (hi.trans high)⟩,
    src.trans (si.trans loop.origin),
    ⟨len.trans (dx.trans loop.counts.1), cap.trans (di.trans loop.counts.2)⟩, ?_,
    base.trans (ax.trans loop.dest), lt, copy.publish entry start loop lt mem,
    copy.inputs entry loop lt store, slot.localFields store fields, keep.trans (slot.kept store)⟩
  rw [index, cx, loop.cursor, word, word, BitVec.ofNat_add]
  rfl

/-- Starting at any checked prefix, the helper copies the remaining
outputs in order and reaches the length test with exactly the full count. -/
theorem CloneOutput.complete (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    {n : Nat} {z : State} (loop : CloneOutput body i a b n z) :
    ∃ y, CheckedTrace entry.space.outputs.grant z y ∧
      CloneOutput body i a b body.outputs.val.length y := by
  by_cases done : n = body.outputs.val.length
  · subst n
    exact ⟨z, .refl, loop⟩
  have lt := lt_of_le_of_ne loop.bound done
  obtain ⟨w, copy⟩ := loop.move entry start lt
  obtain ⟨next, step, more⟩ := copy.put entry start loop lt
  obtain ⟨y, rest, full⟩ := more.complete entry start
  exact ⟨y, copy.trace.trans (step.trans rest), full⟩
termination_by body.outputs.val.length - n

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
