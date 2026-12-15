import BtcLean.Impl.ISA.RV64.EngineWitnessCloneTables

/-!
  # Two independent pointer-table responses

  Checked claims:
  * The first allocation grants only the input pointer table.
  * The checked second request, including the zero-output case, grants
    only the corresponding output pointer table and preserves the first.
  * The saved pointer, two counts and original caller links survive.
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

/-- Both tables result from the actual intervening call and two
independently chosen private stack contents. -/
structure ClonePair (body : TxBody) (space : TxCopy.Buffers permissions body)
    (first second : Memory) (a b u v : State) : Prop where
  /-- The first call granted only the input pointer table. -/
  inputs : CloneReply .inPtrs body.inputs.val.length space.inputPointers first a b
  /-- The checked path reaches the second allocation. -/
  tables : CloneTables body b u
  /-- The second call grants the exact output pointer table. -/
  outputs : CloneReply .outPtrs body.outputs.val.length space.outputPointers second u v

variable {first second : Memory} {space : TxCopy.Buffers permissions body}

/-- The requests and replies for both tables preserve the signing frame. -/
theorem ClonePair.kept (pair : ClonePair body space first second a b u v) :
    CloneFrame a.mem v.mem :=
  pair.inputs.kept.trans (pair.tables.kept.trans pair.outputs.kept)

/-- The second table leaves the first grant in place together
with its saved address or either saved length. -/
theorem ClonePair.saved (entry : CloneAt body i method ptr code t c)
    (start : CloneReserve body.inputs.val.length c a)
    (pair : ClonePair body entry.space first second a b u v) :
    readLE v.mem (cloneSP + 224) 8 = TxCopy.inputTable ∧
    readLE v.mem (cloneSP + 64) 8 = word body.inputs.val.length ∧
    readLE v.mem (cloneSP + 56) 8 = word body.outputs.val.length ∧
    readLE v.mem (cloneSP + 240) 8 = window 0 + 8 ∧
    readLE v.mem cloneSP 8 = btcdRV64CalcSignatureHashBase + 136 := by
  obtain ⟨n, tx, back⟩ := pair.inputs.saved entry start
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [pair.outputs.read (by decide) (by decide), pair.tables.mem]
  · simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [DisjointRead.read_field, n]
  · exact Scan.read_eight ..
  · simp (disch := decide) only [DisjointRead.read_field, tx]
  iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact back

/-- Two guarded runtime calls recover both allocation addresses with
the same source transaction and independently arbitrary lower stack bytes. -/
theorem CloneReserve.pair (entry : CloneAt body i method ptr code t c)
    (sizes : CloneTypes c.mem) (start : CloneReserve body.inputs.val.length c a)
    (first second : Memory) :
    ∃ b u v, ClonePair body entry.space first second a b u v := by
  obtain ⟨b, inputs⟩ := start.answer entry sizes first
  obtain ⟨u, tables⟩ := inputs.output entry start
  have keep := start.kept.trans (inputs.kept.trans tables.kept)
  obtain ⟨v, outputs⟩ := answerClone (site := .outPtrs) tables.request inputs.prior
    entry.space.outputPointers entry.tx.limits.outputs (sizes.after keep.kept _) (keep.guard entry)
    second
  exact ⟨b, u, v, inputs, tables, outputs⟩

/-- Every earlier permission remains available after both calls. -/
theorem ClonePair.before (pair : ClonePair body space first second a b u v) :
    permissions.Within space.outputPointers.grant :=
  ⟨fun x h => pair.outputs.prior.1 x (pair.inputs.prior.1 x h),
    fun x h => pair.outputs.prior.2.1 x (pair.inputs.prior.2.1 x h),
    fun x h => pair.outputs.prior.2.2 x (pair.inputs.prior.2.2 x h)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
