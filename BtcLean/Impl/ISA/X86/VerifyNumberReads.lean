import BtcLean.Impl.ISA.X86.VerifySuffix

/-!
  # Preserving the locking script through the verifier calls

  A later template check may read both the size and the contents
  of the original script. The protected bytes stay live through
  the two allocations and lie outside both interpreter frames.

  Checked claims:
  * The original storage and script bytes survive both interpreters
    and subsequent writes in the verifier frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Success Both Effects)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}

/-- At either reached template call the original script remains
available with its original pointer, length and contents. -/
theorem Suffix.lockingBytes {bytes : List UInt8}
    (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (effects : Effects live t.regs low sp (r 9) t.mem u.mem)
    {heap : Memory} (frame : Framed u.mem heap sp 2632) :
    Core.Storage heap (r 6) data bytes.length ∧ Core.ScriptRange heap data stop bytes := by
  have current := locking.after path start.2.1
  have obj : Protected live low sp (r 9) (r 6) 32 := ⟨h.script.1, h.script.2, locking.object⟩
  have safe : Protected live low sp (r 9) data bytes.length := ⟨span, gap, locking.script⟩
  refine ⟨Core.Storage.after ?_ frame locking.object.1, current.view.after ?_⟩
  · have size := lockingRead start.1 effects (obj.field 28 4 (by decide))
    have addr : readLE u.mem (r 6) 8 = readLE t.mem (r 6) 8 := by
      simpa using lockingRead start.1 effects (obj.field 0 8 (by decide))
    unfold Core.Storage
    erw [size, addr]
    exact current.storage
  intro i hi
  apply (frame.byte locking.script.1 hi).trans
  have eq := lockingRead start.1 effects (safe.field i 1 (by omega))
  rw [readByte, readByte] at eq
  simpa [Tokenizer.word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify
