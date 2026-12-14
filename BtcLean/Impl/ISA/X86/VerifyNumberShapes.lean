import BtcLean.Impl.ISA.X86.VerifyShapes
import BtcLean.Impl.ISA.Core.ScriptRange

/-!
  # Template queries after a numeric push and up to 201 NOPs

  The caller binds the script object in RDI to a byte range.
  Both helpers inspect bytes from this range when the length
  could match the template.

  Checked claims:
  * The linked P2SH query returns false, including at length 23.
  * The linked witness query returns false at every allowed length.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {base sp fs data : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {n : Nat} {f : Flags}

private theorem numberHead_of_range {op : UInt8} {count width : Nat} {stop input : Word}
    (view : Core.ScriptRange m data stop (op :: List.replicate count 97))
    (ptr : UserSpan p.readable input 8) (obj : DisjointRead sp width input 32)
    (bytes : UserSpan p.readable data (op :: List.replicate count 97).length)
    (gap : DisjointRead sp width data (op :: List.replicate count 97).length)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (lo : 4 ≤ (op :: List.replicate count 97).length) :
    NumberHead p m sp input data width (op :: List.replicate count 97).length := by
  have first := view.contents 0 (by simp)
  change m (data + 0) = op.toBitVec at first
  rw [VectorFrame.addZero] at first
  refine ⟨ptr, obj, bytes, gap, ?_, ?_, ?_⟩
  · rw [first]
    change 81 ≤ op.toNat
    omega
  · rw [first]
    change op.toNat ≤ 96
    omega
  cases count with
  | zero => simp at lo
  | succ k =>
    have second := view.contents 1 (by simp)
    simpa [word, List.replicate_succ] using second

/-- A script that pushes a positive number and executes up to
201 NOPs fails the P2SH query and preserves the caller frame. -/
theorem numberP2SH (mapped : Mapped base coreAMD64IsPayToScriptHash m)
    (safe : DisjointRead sp 24 base coreAMD64IsPayToScriptHash.size)
    (read : UserSpan p.readable sp 32) (write : UserSpan p.writable sp 24)
    (stack : r 4 = sp + 24) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4)
    {op : UInt8} {count : Nat} {stop : Word}
    (layout : Core.Storage m (r 7) data (op :: List.replicate count 97).length)
    (view : Core.ScriptRange m data stop (op :: List.replicate count 97))
    (ptr : UserSpan p.readable (r 7) 8) (obj : DisjointRead sp 24 (r 7) 32)
    (bytes : UserSpan p.readable data (op :: List.replicate count 97).length)
    (gap : DisjointRead sp 24 data (op :: List.replicate count 97).length)
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 24 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsPayToScriptHash.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 24) := by
  refine p2shMiss mapped safe read write stack link size (obj.field 28 4 (by decide))
    layout (by simp; omega) ?_ tls key ex
  intro lo _
  exact numberHead_of_range view ptr obj bytes gap pos bound opcode lo

/-- A script that pushes a positive number and executes up to
201 NOPs fails the witness query and preserves the caller frame. -/
theorem numberWitness (mapped : Mapped base coreAMD64IsWitnessProgram m)
    (safe : DisjointRead sp 72 base coreAMD64IsWitnessProgram.size)
    (read : UserSpan p.readable sp 80) (write : UserSpan p.writable sp 72)
    (stack : r 4 = sp + 72) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4)
    {op : UInt8} {count : Nat} {stop : Word}
    (layout : Core.Storage m (r 7) data (op :: List.replicate count 97).length)
    (view : Core.ScriptRange m data stop (op :: List.replicate count 97))
    (ptr : UserSpan p.readable (r 7) 8) (obj : DisjointRead sp 72 (r 7) 32)
    (bytes : UserSpan p.readable data (op :: List.replicate count 97).length)
    (gap : DisjointRead sp 72 data (op :: List.replicate count 97).length)
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 72 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsWitnessProgram.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 72) := by
  refine witnessMiss mapped safe read write stack link size (obj.field 28 4 (by decide))
    layout (by simp; omega) ?_ tls key ex
  intro lo _
  exact numberHead_of_range view ptr obj bytes gap pos bound opcode lo

end BtcLean.Impl.ISA.X86.Verify
