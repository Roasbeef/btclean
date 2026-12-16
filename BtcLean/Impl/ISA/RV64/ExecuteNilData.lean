import BtcLean.Impl.ISA.RV64.ExecutePushData
import BtcLean.Impl.ISA.RV64.ExecuteNopFinish

/-!
  # RV64 nil singleton after a final opcode

  Checked claims:
  * The original unmarked receiver and the final nil slot provide
    all fields for the terminal Step continuation.
  * At the last cursor the checked depth test, ordinal store and
    DropN conversion leave these fields intact.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {live protect finalLive : Word → Prop} {respond : State → Option State}
  {old pair script len cap main alt data : Word} {bytes : List UInt8}
  {pos ordinal count n : Nat}

private theorem unmarked (m : Memory) (vm pair script len cap : Word)
    (r : Nat → Word) (main alt : Word) :
    readLE (completed m vm pair script len cap r main alt) (vm + 82) 1 = 0 := by
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
  exact stacksModel_unmarked vm pair len r main alt

/-- The last dispatch and original control fields identify a single
remaining slice without restricting its pointer, length or capacity. -/
theorem PushAfter.singleData {buf size room : Word}
    (state : PushAfter live m old vm main ra g data 1 bytes pos n 1 ordinal count t)
    (slice : SliceAt t.mem main buf size room)
    (control : PushControl vm s.mem t.mem)
    (h : Success p live old vm pair m r script len cap main alt s) :
    SingletonData live m old vm main ra buf size room t.mem := by
  have model := (returnedFrame h).bytes
  obtain ⟨index, length, tap, depth, minimal, alt⟩ := state.fields
  refine ⟨state.calls, ⟨index, length, ?_, ?_, tap⟩, state.header, slice,
    alt, depth, minimal, state.kept⟩
  · exact control.2.1.trans ((model.read 82 1 (by decide)).trans (unmarked ..))
  exact control.2.2.trans ((model.read 392 8 (by decide)).trans (completed_noWitness ..))

/-- A final nil slice in the ordinary locking script retains the stack
and plain-control fields required by the terminal Step path. -/
theorem PushAfter.nilData
    (state : PushAfter live m old vm main ra g data 1 bytes pos n 1 ordinal count t)
    (nil : SliceAt t.mem main 0 0 0)
    (control : PushControl vm s.mem t.mem)
    (h : Success p live old vm pair m r script len cap main alt s) :
    StepData live m old vm main ra t.mem := by
  exact state.singleData nil control h

/-- At the final cursor Step checks depth one, advances the ordinal,
and drops the empty alternate stack with the nil operand still intact. -/
theorem PushAfter.nilDrop {capacity : Word}
    (state : PushAfter live m old vm main ra (r 27) (r 10) 1 bytes bytes.length
      capacity.toNat 1 ordinal count t)
    (single : StepData live m old vm main ra t.mem)
    (engine : Allocated p live old vm 440)
    (ctx : ParseInput p live m old (r 27) (r 10) capacity bytes)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27)) (drop : DropImages p live old m)
    (clear : Clear old vm 440) (item : Clear old main 24)
    (apart : DisjointRead main 24 vm 440) (free : StackClear live old)
    (regions : DropLive live protect old vm main) (runtime : Runtime p respond protect t)
    (size : bytes.length ≤ 10000) :
    ∃ u, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 t u ∧
      u.pc = btcdRV64EngineStepBase + 292 ∧ u.regs 2 = base old ∧ u.regs 27 = r 27 ∧
      StepData live m old vm main ra u.mem := by
  obtain ⟨w, run, call⟩ := state.drop ctx env images engine size (by decide)
  obtain ⟨a, via, dropped⟩ := call.run run
    (engine.preserved state.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop (frameAccess image ctx) free regions.original regions.link runtime
  exact ⟨a, via, dropped.1, dropped.2.1.trans (drop_top old), dropped.2.2.1,
    single.dropped dropped engine regions clear item apart free⟩

end BtcLean.Impl.ISA.RV64.Execute
