import BtcLean.Impl.ISA.X86.EngineWitnessCloneRows

/-!
  # Three ordered transaction allocations

  Checked claims:
  * Independent responses grant two tables and then the exact input rows.
  * The third response keeps the local header and the saved input count.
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

/-- The checked callers separate the three typed runtime replies. -/
structure CloneLaunch (body : TxBody) (space : TxCopy.Buffers permissions body)
    (first second third : Memory) (b c d e f g : State) : Prop where
  /-- Both pointer table replies are in order. -/
  pair : ClonePair body space first second b c d e
  /-- The next path creates the header and requests the input records. -/
  rows : CloneRows body e f
  /-- Each input receives 96 fresh bytes. -/
  inputs : CloneReply .inputs body.inputs.val.length space.inputs third f g

/-- The caller fields above BP survive all three services. -/
theorem CloneLaunch.kept (run : CloneLaunch body space first second third b c d e f g) :
    CloneFrame b.mem g.mem :=
  run.pair.kept.trans (run.rows.frame.trans run.inputs.kept)

/-- The third request uses the reached input count. Its response
retains the measured local and permits a new stack choice. -/
theorem ClonePair.launch (entry : CloneAt body i method ptr code t a)
    (sizes : CloneTypes a.mem) (start : CloneRequest body a b)
    (pair : ClonePair body space first second b c d e) (third : Memory) :
    ∃ f g, CloneLaunch body space first second third b c d e f g := by
  obtain ⟨f, rows⟩ := pair.rows entry start
  have frame := pair.kept.trans rows.frame
  obtain ⟨g, inputs⟩ := answerClone rows.ask pair.before space.inputs entry.tx.limits.inputs
    (sizes.after (start.kept frame)) (start.guard entry frame) third
  exact ⟨f, g, pair, rows, inputs⟩

/-- Every prior access remains legal under the third grant. -/
theorem CloneLaunch.before (run : CloneLaunch body space first second third b c d e f g) :
    permissions.Within space.inputs.grant :=
  ⟨fun x h => run.inputs.prior.1 x (run.pair.before.1 x h),
    fun x h => run.inputs.prior.2.1 x (run.pair.before.2.1 x h),
    fun x h => run.inputs.prior.2.2 x (run.pair.before.2.2 x h)⟩

/-- The third reply preserves the entire local and its input count. -/
theorem CloneLaunch.localFields (run : CloneLaunch body space first second third b c d e f g) :
    CloneLocal body g.mem ∧ readLE g.mem (cloneSP + 40) 8 = word body.inputs.val.length :=
  ⟨run.inputs.localFields run.rows.fields,
    (run.inputs.read (by decide) (by decide)).trans run.rows.count⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
