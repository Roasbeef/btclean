import BtcLean.Impl.ISA.X86.EngineWitnessCloneLaunch
import BtcLean.Impl.ISA.X86.ExecuteCloneLoop

/-!
  # The first input test in the x86-64 copy helper

  Checked claims:
  * The restored transaction address selects the first pointer table.
  * Both bounds, the allocated array and the zero cursor reach +320.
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

variable {space : TxCopy.Buffers permissions body}

/-- The checked setup reaches the loop test with the original
table, count and measured input destination. -/
structure CloneCursor (body : TxBody) (g z : State) : Prop where
  /-- The path to the loop uses only the original permissions. -/
  trace : CheckedTrace permissions g z
  /-- The next instruction tests the input cursor. -/
  pc : z.pc = btcdAMD64ShallowCopyTxBase + 320
  /-- The caller retains its stack, thread, segment and zero vector. -/
  caller : z.regs 4 = cloneSP + 8 ∧ z.regs 5 = cloneSP + 232 ∧ z.regs 14 = 0x6000 ∧
    z.fsBase = g.fsBase ∧ z.regs 46 = 0 ∧ z.regs 47 = 0
  /-- The two source registers hold the original transaction and its table. -/
  origin : z.regs 2 = window 0 + 8 ∧ z.regs 6 = 0x1000000
  /-- Both bounds have the same actual length. -/
  counts : z.regs 7 = word body.inputs.val.length ∧ z.regs 8 = word body.inputs.val.length
  /-- The cursor begins at zero. -/
  cursor : z.regs 1 = 0
  /-- The destination remains the allocated array. -/
  dest : z.regs 0 = TxCopy.inputRows
  /-- The three spill slots retain their actual sources. -/
  mem : z.mem = storeLE 8 (storeLE 8 (storeLE 8 g.mem (cloneSP + 224) TxCopy.inputRows)
    (cloneSP + 216) 0x1000000) (cloneSP + 64) (word body.inputs.val.length)

/-- The active source pointer and count, the fresh row array and
the two checked caller saves reach the first loop test. -/
theorem CloneLaunch.cursor (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (run : CloneLaunch body space first second third b c d e f g) :
    ∃ z, CloneCursor body g z := by
  obtain ⟨pc, top, bp, gor, _, lo, hi⟩ := run.inputs.returns
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept run.kept)
  obtain ⟨_, z, step, loc, dx, idx, di, si, cap, ax, sp, old, thr, tls, l, h, mem⟩ :=
    cloneLoop (f := g.flags) (fs := g.fsBase) image ex (writable (by decide) (by decide))
      (readable (by decide)) top (start.high entry run.kept).2.2 (readable (by decide))
      (separate (by decide) (by decide) (by decide))
  change g.pc = btcdAMD64ShallowCopyTxBase + 266 at pc
  rw [← pc] at step
  have rows : g.regs 0 = TxCopy.inputRows := by
    rw [run.inputs.ptr, CloneArray.address,
      ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt entry.tx.valid))]
    rfl
  obtain ⟨table, n⟩ := start.source entry run.kept
  refine ⟨z, step, loc, ⟨sp.trans top, old.trans bp, thr.trans gor, tls, l.trans lo, h.trans hi⟩,
    ⟨dx, si.trans table⟩, ⟨di.trans n, cap.trans run.localFields.2⟩, idx, ax.trans rows, ?_⟩
  rw [mem, cloneLoopMem, rows, n, table]

/-- The three saves leave BP and its two neighbors untouched. -/
theorem CloneCursor.frame (cursor : CloneCursor body g z) : CloneFrame g.mem z.mem := by
  apply CloneFrame.stack
  rw [cursor.mem]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
