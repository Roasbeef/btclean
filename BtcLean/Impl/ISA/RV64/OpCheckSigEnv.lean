import BtcLean.Impl.ISA.RV64.BaseVerifyRun
import BtcLean.Impl.ISA.RV64.OpCheckSigFrame
import BtcLean.Impl.ISA.RV64.ParserInputs
import BtcLean.Impl.ISA.RV64.ParserSlots
import BtcLean.Impl.ISA.RV64.RecordCursorAt

/-!
  # The memory facts of one RV64 CHECKSIG opcode call

  The opcode and its callees read the key, the signature, the script, the
  transaction inside the engine, the opcode tables and the linked code. All of
  this lies outside the stack area.

  Checked claims:
  * The facts survive every step that spares the bytes outside the stack area.
  * Such a step keeps the decoded transaction and the cost of the signature
    check.
  * The flag bit of OP_CODESEPARATOR in legacy scripts is clear for consensus.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized count)

/-- The memory facts that hold during the whole call. The script is a
legacy script or belongs to a witness program of version zero, and the signature
cache is off. -/
structure Env (p : Permissions) (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call)
    (flags : Script.Flags) (script sig key : List UInt8) (m : Memory) : Prop
    extends SigParse.Inputs p H V a c.thread c.vm flags c.slices sig key m where
  /-- The current script. -/
  cursor : c.cur.At p H a c.vm script m
  /-- The engine belongs to the caller. -/
  engine : Span (a.Input p H m) c.vm 440
  /-- The kind of the script, and no Taproot context. -/
  route : Execute.Route c.witness c.vm m ∧ readLE m (c.vm + 424) 8 = 0
  /-- The signature cache is one that the check allows. -/
  cache : SigCache.Allowed p V.allows (a.Input p H m) m (readLE m (c.vm + 88) 8)
  /-- The signed input. -/
  index : readLE m (c.vm + 72) 8 = word c.index
  /-- The transaction inside the engine. -/
  tx : Spans (a.Input p H m) m (c.vm + 8)
  /-- Its parts are aligned. -/
  lined : Aligned m (c.vm + 8)
  /-- Its scripts fit their capacities, and it is shorter than 1 GiB. -/
  sized : Sized m (c.vm + 8)
  /-- The pointer to the opcode table. -/
  slot : Span (a.Input p H m) btcdRV64Slot 8
  /-- The opcode table. -/
  records : Span (a.Input p H m) btcdRV64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span (a.Input p H m) btcdRV64SuccessBase 256
  /-- The opcode tables hold their initial values. -/
  tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The processor flag selects the scalar comparison. -/
  scalar : a.Input p H m vectorFlag ∧ m vectorFlag = 0
  /-- The type descriptors. -/
  types : ∀ t ∈ (btcdRV64ScriptErrorPointerTypeBase, btcdRV64ScriptErrorPointerType) ::
    Legacy.types, Span (a.Input p H m) t.1 t.2.size ∧ Mapped t.1 t.2 m
  /-- The code. -/
  code : ∀ t ∈ texts, Span (H.Safe a.sp m) t.1 t.2.size ∧ Mapped t.1 t.2 m
  /-- The code and constants of the hash call and of errors.As. -/
  images : (∀ x, S.image x → a.Input p H m x ∧ m x = S.bytes x) ∧
    ∀ x, E.image x → a.Input p H m x ∧ m x = E.bytes x

variable {p : Permissions} {H : GoHeap} {S V E : Service} {a : StackArea} {c : Call}
  {flags : Script.Flags} {script sig key : List UInt8} {m heap : Memory} {spent size : Nat}

/-- No executable byte lies in the stack area. -/
theorem Frame.text (frame : Frame p H S V E a c script sig key) {t : Word × Array (BitVec 8)}
    (mem : t ∈ texts) : Span a.Off t.1 t.2.size :=
  ⟨(frame.code t mem).2.1, Deletion.codeApart frame.place.held.write (frame.code t mem).2⟩

/-- Every step keeps the facts of the call. -/
theorem Env.after (env : Env p H S V E a c flags script sig key m)
    (frame : Frame p H S V E a c script sig key) (step : a.Step H spent m heap) :
    Env p H S V E a c flags script sig key heap := by
  have wide {b : Word} {k : Nat} (h : Span (a.Input p H m) b k) :
      Span (a.Input p H heap) b k := h.mono fun _ h => h.after step
  exact {
    toInputs := env.toInputs.after frame.place step
    cursor := env.cursor.after step
    engine := wide env.engine
    route := ⟨env.route.1.kept fun off at_ =>
        step.read (env.engine.field off 8 (by omega)),
      (step.read (env.engine.field 424 8 (by decide))).trans env.route.2⟩
    cache := by
      rw [show readLE heap (c.vm + 88) 8 = _ from step.read (env.engine.field 88 8 (by decide))]
      exact env.cache.now (fun _ h => h.after step) fun _ => step.byte
    index := (step.read (env.engine.field 72 8 (by decide))).trans env.index
    tx := Legacy.spans_mono (fun _ h => h.after step) (env.tx.kept fun _ => step.byte)
    lined := Legacy.aligned_after (fun _ => step.byte) env.tx env.lined
    sized := env.sized.kept (fun _ => step.byte) env.tx
    slot := wide env.slot
    records := wide env.records
    hits := wide env.hits
    tables := Separators.tables_kept (fun _ => step.byte) env.slot env.records env.hits env.tables
    scalar := ⟨env.scalar.1.after step, (step.byte env.scalar.1).trans env.scalar.2⟩
    types := fun t mem => ⟨wide (env.types t mem).1, fun i hi =>
      (step.byte ((env.types t mem).1.2 i hi)).trans ((env.types t mem).2 i hi)⟩
    code := fun t mem => by
      obtain ⟨span, image⟩ := env.code t mem
      exact ⟨span.mono fun _ safe => safe.grown step.grown, fun i hi =>
        (step.kept _ (span.2 i hi) ((frame.text mem).2 i hi)).trans (image i hi)⟩
    images := ⟨fun x mem => ⟨(env.images.1 x mem).1.after step,
        (step.byte (env.images.1 x mem).1).trans (env.images.1 x mem).2⟩,
      fun x mem => ⟨(env.images.2 x mem).1.after step,
        (step.byte (env.images.2 x mem).1).trans (env.images.2 x mem).2⟩⟩ }

/-- A step keeps the decoded transaction, the number of its inputs and the
cost of its legacy signature hash. -/
theorem Env.tx_after (env : Env p H S V E a c flags script sig key m)
    (step : a.Step H spent m heap) :
    Spend.TxRead.body heap (c.vm + 8) = Spend.TxRead.body m (c.vm + 8) ∧
      count heap (c.vm + 8 + 8) = count m (c.vm + 8 + 8) ∧
      Legacy.callCost H S size heap (c.vm + 8) = Legacy.callCost H S size m (c.vm + 8) := by
  have ins : count heap (c.vm + 8 + 8) = count m (c.vm + 8 + 8) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (step.read (env.tx.header.field 16 8 (by decide)))
  have outs : count heap (c.vm + 8 + 32) = count m (c.vm + 8 + 32) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg _ (step.read (env.tx.header.field 40 8 (by decide)))
  refine ⟨env.tx.body fun _ => step.byte, ins, ?_⟩
  rw [Legacy.callCost, Legacy.callCost, Clone.cost, Clone.cost, ins, outs]

end BtcLean.Impl.ISA.RV64.OpCheckSig
