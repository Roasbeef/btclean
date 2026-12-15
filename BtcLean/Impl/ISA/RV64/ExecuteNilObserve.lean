import BtcLean.Impl.ISA.RV64.ExecuteNilData
import BtcLean.Impl.ISA.RV64.ExecutePushVerdict

/-!
  # RV64 final error after consuming the only nil item

  Checked claims:
  * The linked Step, loop and condition check consume the nil slice.
  * The false branch boxes error 10 and returns to the caller with
    a non-nil error and zero remaining stack depth.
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

/-- Step and the loop enter the final condition check, which pops
the sole nil item and receives a false result and nil error. -/
theorem StepData.observeFrom (single : StepData live m old vm main ra t.mem)
    (pc : t.pc = btcdRV64EngineStepBase + 292) (top : t.regs 2 = base old)
    (thread : t.regs 27 = r 27) (engine : Allocated p live old vm 440)
    (slot : Span p.readable main 24) (align : main.toNat % 8 = 0)
    (env : Setup p live old m) (images : Images p live old m) (checks : CheckImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) bytes)
    (clear : Clear old vm 440) (item : Clear old main 24)
    (apart : DisjointRead main 24 vm 440) (free : StackClear live old) :
    CheckedArrives p t (Observed live m old vm main ra (r 27)) := by
  obtain ⟨_, u, step, _, last, done⟩ :=
    single.finishFrom pc top thread engine apart env images ctx clear
  obtain ⟨v, test, condition⟩ := done.check env images ctx
  obtain ⟨w, run, result⟩ :=
    condition.observeFrom engine slot align env checks ctx clear item free
  exact ⟨w, (step.tail last).trans (test.trans run), v.mem, condition.2.2.2.2.2.2, result⟩

/-- A false PopBool result at depth zero supplies a real ErrEvalFalse
conversion request and the resulting error survives the public RET. -/
theorem Observed.reject (obs : Observed live m old vm main ra (r 27) t)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (checks : CheckImages p live old m) (drop : DropImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) bytes)
    (clear : Clear old vm 440) (free : StackClear live old)
    (regions : RejectLive live protect old vm) (runtime : Runtime p respond protect t)
    (even : ra &&& ~~~1 = ra) :
    ∃ before result, ViaConversion p protect respond (btcdRV64CheckErrorConditionBase + 340)
      10 0x5ae763 44 t before ∧ (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧
      CheckedStep p before result ∧ PushReturned live m old vm ra (r 27) 0 false result := by
  obtain ⟨prior, ⟨calls, _, _, _, kept⟩, pop⟩ := obs
  have popped : PoppedStack prior (base old) vm (r 27) 0 false t := pop
  obtain ⟨u, via, box⟩ :=
    popped.reject calls kept engine env checks drop ctx free clear regions runtime
  have layout := ctx.access.layout
  obtain ⟨before, result, path, ret, last, final⟩ :=
    box.finish images (region layout.read env.read) (aligned layout.read layout.aligned) even
  exact ⟨before, result, via.append path, ret, last, final⟩

end BtcLean.Impl.ISA.RV64.Execute
