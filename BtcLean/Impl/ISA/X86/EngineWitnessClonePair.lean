import BtcLean.Impl.ISA.X86.EngineWitnessCloneTables

/-!
  # Both live pointer tables

  Checked claims:
  * Independent allocator scratch bytes preserve the first pointer
    and both lengths up to construction of the local header.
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

/-- Both table responses are ordered by the checked path between them. -/
structure ClonePair (body : TxBody) (space : TxCopy.Buffers permissions body)
    (first second : Memory) (a b u v : State) : Prop where
  /-- The first call granted only the input pointer table. -/
  inputs : CloneReply .inPtrs body.inputs.val.length space.inputPointers first a b
  /-- The checked path reaches the second allocation. -/
  tables : CloneTables body b u
  /-- The second call grants the exact output pointer table. -/
  outputs : CloneReply .outPtrs body.outputs.val.length space.outputPointers second u v


variable {space : TxCopy.Buffers permissions body}

/-- The caller and the transaction survive both replies. -/
theorem ClonePair.kept (pair : ClonePair body space first second b c d e) :
    CloneFrame b.mem e.mem :=
  pair.inputs.kept.trans (pair.tables.frame.trans pair.outputs.kept)

/-- The first allocated address and both saved lengths survive
the second response, including the empty output case. -/
theorem ClonePair.saved (start : CloneRequest body a b)
    (pair : ClonePair body space first second b c d e) :
    readLE e.mem (cloneSP + 224) 8 = TxCopy.inputTable ∧
    readLE e.mem (cloneSP + 64) 8 = word body.inputs.val.length ∧
    readLE e.mem (cloneSP + 56) 8 = word body.outputs.val.length := by
  have putLink (h : Memory) (v : Word) :
      storeLE 8 h cloneSP v = storeLE 8 h (cloneSP + 0) v := rfl
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [pair.outputs.read (by decide) (by decide), pair.tables.mem, putLink]
    simp (disch := decide) only [DisjointRead.read_field, readLE_store64]
  rw [pair.inputs.read (by decide) (by decide), start.mem, putLink]
  simp (disch := decide) only [DisjointRead.read_field, readLE_store64]

/-- Any scratch choice after the first grant still reaches the
second fresh table through the measured output request. -/
theorem CloneReply.pair (entry : CloneAt body i method ptr code t a)
    (sizes : CloneTypes a.mem) (start : CloneRequest body a b)
    (inputs : CloneReply .inPtrs body.inputs.val.length entry.space.inputPointers first b c)
    (second : Memory) : ∃ d e, ClonePair body entry.space first second b c d e := by
  obtain ⟨d, tables⟩ := inputs.output entry start
  have frame := inputs.kept.trans tables.frame
  obtain ⟨e, outputs⟩ := answerClone tables.ask inputs.prior entry.space.outputPointers
    entry.tx.limits.outputs (sizes.after (start.kept frame)) (start.guard entry frame) second
  exact ⟨d, e, inputs, tables, outputs⟩

/-- Every earlier permission remains available after both calls. -/
theorem ClonePair.before (pair : ClonePair body space first second a b u v) :
    permissions.Within space.outputPointers.grant :=
  ⟨fun x h => pair.outputs.prior.1 x (pair.inputs.prior.1 x h),
    fun x h => pair.outputs.prior.2.1 x (pair.inputs.prior.2.1 x h),
    fun x h => pair.outputs.prior.2.2 x (pair.inputs.prior.2.2 x h)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
