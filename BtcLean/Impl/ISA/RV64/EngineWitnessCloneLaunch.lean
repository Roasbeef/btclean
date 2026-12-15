import BtcLean.Impl.ISA.RV64.EngineWitnessCloneRows

/-!
  # The three allocations before the input loop

  Checked claims:
  * All three requests have the measured descriptor sizes and counts.
  * The actual data pointer and both saved links survive the third reply.
  * The local transaction still has its eight measured header fields.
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

variable {first second third : Memory} {s x y : State}

/-- The reached allocations use three independently chosen private stacks.
The tables and input rows extend the original permissions in that order. -/
structure CloneLaunch (body : TxBody) (space : TxCopy.Buffers permissions body)
    (first second third : Memory) (c a b u v s x y : State) : Prop where
  /-- The original first request remains checked. -/
  start : CloneReserve body.inputs.val.length c a
  /-- The source counts govern both table allocations. -/
  pair : ClonePair body space first second a b u v
  /-- Both returned table pointers appear in the new local transaction. -/
  built : CloneBuilt body v s
  /-- The row count comes from the unmodified source. -/
  rows : CloneRows body s x
  /-- One array now has room for every input record. -/
  array : CloneReply .inputs body.inputs.val.length space.inputs third x y

/-- The response has one fresh 96-byte row per actual input. -/
theorem CloneReserve.launch (entry : CloneAt body i method ptr code t c)
    (sizes : CloneTypes c.mem) (start : CloneReserve body.inputs.val.length c a)
    (first second third : Memory) :
    ∃ b u v s x y, CloneLaunch body entry.space first second third c a b u v s x y := by
  obtain ⟨b, u, v, pair⟩ := start.pair entry sizes first second
  obtain ⟨s, built⟩ := pair.build entry start
  obtain ⟨x, rows⟩ := built.rows entry start pair
  have keep := start.kept.trans (pair.kept.trans (built.kept.trans rows.kept))
  obtain ⟨y, array⟩ := answerClone (site := .inputs) rows.request pair.before entry.space.inputs
    entry.tx.limits.inputs (sizes.after keep.kept _) (keep.guard entry) third
  exact ⟨b, u, v, s, x, y, start, pair, built, rows, array⟩

variable {space : TxCopy.Buffers permissions body}

/-- The original code, source records and signing return survive all three allocations. -/
theorem CloneLaunch.kept (run : CloneLaunch body space first second third c a b u v s x y) :
    CloneFrame c.mem y.mem :=
  run.start.kept.trans (run.pair.kept.trans
    (run.built.kept.trans (run.rows.kept.trans run.array.kept)))

/-- All local header fields survive the independent third runtime reply. -/
theorem CloneLaunch.fields (run : CloneLaunch body space first second third c a b u v s x y) :
    CloneLocal body y.mem :=
  run.array.localFields (run.rows.fields run.built)

/-- The saved transaction address, input count and helper return word
remain available after the allocator returns. -/
theorem CloneLaunch.saved (entry : CloneAt body i method ptr code t c)
    (run : CloneLaunch body entry.space first second third c a b u v s x y) :
    readLE y.mem (cloneSP + 240) 8 = window 0 + 8 ∧
    readLE y.mem (cloneSP + 40) 8 = word body.inputs.val.length ∧
    readLE y.mem cloneSP 8 = btcdRV64CalcSignatureHashBase + 136 := by
  obtain ⟨_, _, _, tx, link⟩ := run.pair.saved entry run.start
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [run.array.read (by decide) (by decide), run.rows.mem]
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (run.built.frame _ _ (separate (by decide) (by decide) (by decide))).trans tx
  · exact Scan.read_eight ..
  rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact (run.built.frame _ _ (separate (by decide) (by decide) (by decide))).trans link

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
