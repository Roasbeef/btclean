import BtcLean.Impl.ISA.RV64.VerifyZeroEntry
import BtcLean.Impl.ISA.RV64.VerifyCountData
import BtcLean.Impl.ISA.RV64.EvalCopySuffix

/-!
  # RV64 VerifyScript inputs for a NOP suffix after OP_0

  The interpreter will read the locking script again after allocating
  the first stack element. The script, reader and dispatch table must
  survive that allocation.

  Checked claims:
  * The original verifier frame keeps the new execution-data fields
    live. The second call supplies all remaining suffix inputs from the
    same locking script and linked constants.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {live remaining : Word → Prop} {m : Memory} {r : Nat → Word}
  {bias base sp guard canary data stop : Word} {s : State} {bytes : List UInt8}

/-- The second interpreter call receives a script and reader protected
from allocation, live position and flag fields and the linked OP_NOP
dispatch and size constants. -/
theorem Zero.suffix (zero : Zero p live remaining m bias sp guard canary r)
    (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop bytes)
    (constants : CountData p m (bias + coreRV64EvalScriptBase) sp (r 15))
    (table : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (object : Span live (r 11) 32) (apart : DisjointRead (child sp + -112) 112 (r 11) 32)
    (script : Span live data bytes.length) (readable : Span p.readable data bytes.length)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (intact : Intact r sp canary m s.mem) :
    Eval.Copy.Suffix p live s.mem s.regs (bias + coreRV64EvalScriptBase) (child sp)
      data bytes.length := by
  have ⟨_, _, dst, obj, _, _, _, record, _⟩ := call
  have frame := zero.frame.1.mono zero.subset
  refine ⟨?_, ?_, reader, ?_, ?_, constants.inputs frames env call intact, table, ?_⟩
  · rw [record, BitVec.add_assoc]
    exact frame.field 380 4 (by decide)
  · rw [record, BitVec.add_assoc]
    exact frame.field 377 1 (by decide)
  · rw [obj, dst]
    exact ⟨object, apart, locking.object.1.storeField 56 24 (by decide)⟩
  · rw [dst]
    exact ⟨script, readable, locking.script.1.storeField 56 24 (by decide)⟩
  · rw [dst]
    exact constants.safe.1.1.storeField 56 24 (by decide)

end BtcLean.Impl.ISA.RV64.Verify
