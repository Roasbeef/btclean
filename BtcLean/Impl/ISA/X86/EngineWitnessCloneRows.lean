import BtcLean.Impl.ISA.X86.EngineWitnessCloneFields

/-!
  # The input allocation after table initialization

  Checked claims:
  * The message fields and input count are in their measured slots
    before the helper reaches the typed input request.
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

/-- The helper has initialized the message and is requesting a
record for every input, before receiving any row storage. -/
structure CloneRows (body : TxBody) (e f : State) : Prop where
  /-- The checked continuation includes the header stores. -/
  trace : CheckedTrace permissions e f
  /-- The caller retains the original segment. -/
  tls : f.fsBase = e.fsBase
  /-- The next call uses the input count twice and the row type. -/
  ask : CloneAsk .inputs body.inputs.val.length f
  /-- The local contains the two new tables. -/
  fields : CloneLocal body f.mem
  /-- The saved count will guard access to the input allocation. -/
  count : readLE f.mem (cloneSP + 40) 8 = word body.inputs.val.length
  /-- The header, spill, and pushed link all lie below BP. -/
  frame : CloneFrame e.mem f.mem

/-- The stores and the request link are confined to the local area. -/
theorem cloneRequest_frame {tx out : Word} :
    CloneFrame m (cloneRequestMem m cloneSP tx out) := by
  apply CloneFrame.stack
  intro x w gap
  have link : DisjointRead cloneSP 8 x w := by simpa using gap.storeField 0 8 (by decide)
  unfold cloneRequestMem
  dsimp only
  erw [link.read_store, (gap.storeField 40 8 (by decide)).read_store,
    cloneHeader_frame _ _ (gap.storeField 136 64 (by decide))]

/-- The second return starts the actual header stores and supplies
the same source pointer and count at the +266 allocation call. -/
theorem ClonePair.rows (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (pair : ClonePair body space first second b c d e) :
    ∃ f, CloneRows body e f := by
  obtain ⟨pc, top, bp, gor, _, lo, hi⟩ := pair.outputs.returns
  obtain ⟨image, ex, _⟩ := entry.clone.after (start.kept pair.kept)
  obtain ⟨_, f, step, loc, sp, old, thr, tls, l, h, typ, len, cap, mem, fields⟩ :=
    cloneRequest (f := e.flags) (fs := e.fsBase) image ex (writable (by decide) (by decide))
      (readable (by decide)) top lo hi (start.high entry pair.kept).2.2 (readable (by decide))
      (separate (by decide) (by decide) (by decide))
  change e.pc = btcdAMD64ShallowCopyTxBase + 122 at pc
  rw [← pc] at step
  have frame : CloneFrame e.mem f.mem := by rw [mem]; exact cloneRequest_frame
  have n := (start.source entry pair.kept).2
  refine ⟨f, step, tls, ⟨loc, ⟨sp, old.trans bp, thr.trans gor, l, h⟩,
    ⟨typ, len.trans n, cap.trans n⟩, ?_, entry.alloc.after (start.kept (pair.kept.trans frame))⟩,
    pair.fields entry start fields, ?_, frame⟩
  · rw [mem, cloneRequestMem]
    exact readLE_store64 ..
  rw [mem, cloneRequestMem]
  rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)), readLE_store64, n]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
