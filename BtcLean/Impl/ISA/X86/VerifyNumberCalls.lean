import BtcLean.Impl.ISA.X86.VerifyNumberReads
import BtcLean.Impl.ISA.X86.VerifyNumberShapes

/-!
  # Both x86-64 template calls after a positive constant and OP_NOPs

  These scripts may have the length of a P2SH or witness program.
  Each linked predicate runs against the prevector and bytes that
  survived the interpreter and helper calls.

  Checked claims:
  * Each reached call returns false using its linked predicate.
  * The verifier receives both misses with its live selection fields.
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

/-- A positive opcode followed by up to 201 OP_NOPs misses both
templates at the verifier's linked call sites. -/
theorem Suffix.numberChecks
    (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: List.replicate count 97))
    (span : Span live data (op :: List.replicate count 97).length)
    (gap : DisjointRead low 136 data (op :: List.replicate count 97).length)
    (bytes : UserSpan p.readable data (op :: List.replicate count 97).length)
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (run : Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf fresh t u)
    (effects : Effects live t.regs low sp (r 9) t.mem u.mem) :
    TemplateReady p u.mem (bias + coreAMD64VerifyScriptBase) sp fs (r 6) := by
  have text := (h.text.preserved path).positive (h.image.mono h.subset) run
  have p2sh := (h.p2sh.1.preserved path).positive h.p2sh.2 run
  have program := (h.program.1.preserved path).positive h.program.2 run
  have shapes := shapeLocations bias
  dsimp only at shapes
  rw [← shapes.1] at p2sh
  rw [← shapes.2] at program
  refine ⟨text, ctx.read, ctx.write, ctx.aligned, ?_, ?_⟩
  · intro heap rs f err frame args ptr miss
    apply callP2SHWith (text.after frame) ctx.read ctx.write p2sh.2.1 _ args ptr miss
    intro mem regs fl next top link script
    have image := (p2sh.after frame).after next
    obtain ⟨layout, view⟩ :=
      h.lockingBytes (u := u) (heap := mem) locking span gap path start effects
        (fun a k safe => (next a k safe).trans (frame a k safe))
    exact numberP2SH image.1 (image.2.2.storeField 1840 24 (by decide))
      (Spend.xSlot ctx.read (by decide)) (Spend.xSlot ctx.write (by decide)) top link
      (by rw [script]; exact locking.size)
      (by rw [script]; exact layout) view (by rw [script]; exact locking.ptr)
      (by rw [script]; exact locking.object.1.storeField 1840 24 (by decide))
      bytes (locking.script.1.storeField 1840 24 (by decide)) limit pos bound opcode
      ctx.tls (ctx.away.1.storeField 1840 24 (by decide)) image.2.1
  intro heap rs f err frame args ptr slot
  apply callWitnessWith (text.after frame) ctx.read ctx.write program.2.1 _ args ptr slot
  intro mem regs fl next top link script
  have image := (program.after frame).after next
  obtain ⟨layout, view⟩ :=
    h.lockingBytes (u := u) (heap := mem) locking span gap path start effects
      (fun a k safe => (next a k safe).trans (frame a k safe))
  exact numberWitness image.1 (image.2.2.storeField 1792 72 (by decide))
    (Spend.xSlot ctx.read (by decide)) (Spend.xSlot ctx.write (by decide)) top link
    (by rw [script]; exact locking.size)
    (by rw [script]; exact layout) view (by rw [script]; exact locking.ptr)
    (by rw [script]; exact locking.object.1.storeField 1792 72 (by decide))
    bytes (locking.script.1.storeField 1792 72 (by decide)) limit pos bound opcode
    ctx.tls (ctx.away.1.storeField 1792 72 (by decide)) image.2.1

end BtcLean.Impl.ISA.X86.Verify
