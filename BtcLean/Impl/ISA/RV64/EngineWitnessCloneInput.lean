import BtcLean.Impl.ISA.RV64.EngineWitnessCloneCursor
import BtcLean.Impl.ISA.Spend.TxCopyPrefix

/-!
  # The input loop invariant

  Checked claims:
  * Each completed table slot points to its own copy of the original record.
  * At the first test, the completed prefix is empty, both saved addresses
    and lengths are correct, and the original message is still live.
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

variable {first second third : Memory} {s x y z : State}

/-- An input test retains the original message and its two new tables.
The completed pointer and record prefixes refer to the original source.
The source address may be indexed from the beginning (offset n) or
already advanced to the current entry (offset zero). -/
structure CloneInput (body : TxBody) (i : Nat) (source : Memory) (n : Nat) (z : State)
    (offset : Nat := n) : Prop where
  /-- Execution is at the condition for another input. -/
  pc : z.pc = btcdRV64ShallowCopyTxBase + 234
  /-- The caller stack and goroutine are live. -/
  caller : z.regs 2 = cloneSP ∧ z.regs 27 = 0x6000
  /-- The message and input slice registers still identify the source. -/
  origin : z.regs 5 = window 0 + 8 ∧ z.regs 6 + word (8 * offset) = 0x1000000 + word (8 * n)
  /-- The source and destination have the same number of records. -/
  counts : z.regs 7 = word body.inputs.val.length ∧ z.regs 8 = word body.inputs.val.length
  /-- The cursor is exactly the number of published records. -/
  cursor : z.regs 9 = word n
  /-- The destination is the fresh input array. -/
  dest : z.regs 10 = TxCopy.inputRows
  /-- The index is in range or at the end. -/
  bound : n ≤ body.inputs.val.length
  /-- Every completed record is at the same index as its source. -/
  done : TxCopy.Prefix source (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96 n z.mem
  /-- All eight new header fields are still live. -/
  fields : CloneLocal body z.mem
  /-- The helper has saved both independent counts. -/
  lengths : readLE z.mem (cloneSP + 64) 8 = word body.inputs.val.length ∧
    readLE z.mem (cloneSP + 40) 8 = word body.inputs.val.length
  /-- The destination and original message are saved separately. -/
  pointers : readLE z.mem (cloneSP + 224) 8 = TxCopy.inputRows ∧
    readLE z.mem (cloneSP + 240) 8 = window 0 + 8
  /-- The linked caller can still recover its return address. -/
  link : readLE z.mem cloneSP 8 = btcdRV64CalcSignatureHashBase + 136
  /-- The current state agrees with the entry's caller and original objects. -/
  kept : CloneFrame source z.mem

/-- The first two assignments after allocation are confined to the helper frame. -/
theorem CloneCursor.kept (step : CloneCursor body y z) : CloneFrame y.mem z.mem := by
  rw [step.mem]
  apply CloneFrame.stack
  · iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]

/-- The fresh table and record array have no published rows at the first test. -/
theorem CloneCursor.beginInputs (entry : CloneAt body i method ptr code t c)
    (run : CloneLaunch body entry.space first second third c a b u v s x y)
    (step : CloneCursor body y z) : CloneInput body i c.mem 0 z := by
  obtain ⟨tx, n, back⟩ := run.saved entry
  refine ⟨step.pc, step.caller, ⟨step.tx, by rw [step.source]⟩, ⟨step.count, step.length⟩,
    step.zero, step.dest, Nat.zero_le _, TxCopy.Prefix.empty, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_,
    run.kept.trans step.kept⟩
  all_goals rw [step.mem]
  · exact (run.fields.save (by decide) (by decide)).save (by decide) (by decide)
  · exact Scan.read_eight ..
  · simp (disch := decide) only [DisjointRead.read_field, n]
  · simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [DisjointRead.read_field, tx]
  iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact back

/-- From a copy entry with the four descriptor sizes installed, the checked
calls and three fresh allocations reach the first loop condition. -/
theorem CloneAt.beginInputs (entry : CloneAt body i method ptr code t c)
    (sizes : CloneTypes c.mem) (first second third : Memory) :
    ∃ a b u v s x y z, CloneLaunch body entry.space first second third c a b u v s x y ∧
      CloneCursor body y z ∧ CloneInput body i c.mem 0 z := by
  obtain ⟨a, start⟩ := entry.reserve
  obtain ⟨b, u, v, s, x, y, run⟩ := start.launch entry sizes first second third
  obtain ⟨z, cursor⟩ := run.cursor entry
  exact ⟨a, b, u, v, s, x, y, z, run, cursor, cursor.beginInputs entry run⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
