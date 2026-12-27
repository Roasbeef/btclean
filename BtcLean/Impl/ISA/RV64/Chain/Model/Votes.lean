import BtcLean.Impl.ISA.RV64.Chain.Model.Library
import BtcLean.Impl.ISA.RV64.Chain.PeriodLibs

/-!
  # What the votes about soft forks need, in the simple program

  Checked claims:
  * `simple_periodLibs`: the simple library meets all contracts of the functions that count
    the votes, and the memory of the model has their constants and method tables.
  * `PeriodLibs.more`: more inputs keep them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.BlockImages
open Go Wide

variable {bytes : Array (BitVec 8)} {G : Program} {S S' : Given} {V : IndexView} {W : StateView}
  {t o f f' : Word}

/-- More inputs keep the assumptions of the functions that count the votes. -/
theorem PeriodLibs.more (h : PeriodLibs G S V W t o f f') (e : Extends S S') :
    PeriodLibs G S' V W t o f f' where
  steps := {
    libs := h.steps.libs.more e
    bulk := h.steps.bulk
    logs := ⟨e.constant h.steps.logs.one, e.constant h.steps.logs.two,
      e.constant h.steps.logs.three⟩
    debug := e.logger h.steps.debug
    trace := e.logger h.steps.trace }
  msg := h.msg
  pointer := e.constant h.pointer
  states := h.states

/-- All assumptions of the functions that count the votes hold at once. -/
theorem simple_periodLibs (small : bytes.size ≤ 0x100000) :
    PeriodLibs simple (given (parts bytes)) indexMaps states 0x5de560#64 logObject 0x2bb4a0#64
      traceFunction where
  steps := {
    libs := {
      rt := simple_runtime
      big := simple_bigLibrary
      math := simple_bigArithmetic
      hashes := simple_hashLibrary
      lib := simple_indexLibrary
      sort := simple_sortLibrary
      types := types_loaded small
      tables := tables_loaded small
      globals := globals_loaded small
      votes := voteTables_loaded small }
    bulk := simple_bulkBarrier
    logs := logTypes_loaded small
    debug := logger rfl small
    trace := traceLogger rfl small }
  msg := simple_messageLibrary
  pointer := nodePointerType_loaded small
  states := simple_stateLibrary

end BtcLean.Impl.ISA.RV64.Chain.Model
