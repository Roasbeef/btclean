import BtcLean.Impl.ISA.X86.EvalLoop
import BtcLean.Impl.ISA.X86.GetOp

/-!
  # Cleanup of the x86-64 EvalScript frame

  The two empty vectors need no destructors or deallocation. The
  caller supplies a return address on the stack and keeps the thread
  canary separate from the interpreter's outputs.

  Checked claims:
  * All six saved registers and the stack pointer are restored.
  * The canary check passes and a decoded RET transfers control to
    the supplied caller with success in EAX.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base sp fs err data canary ret : Word}

private theorem upper (out : Outputs p sp err data)
    (frame : Framed (result err data m) heap sp 1784)
    (off : Word) (lo : 1784 ≤ off.toNat) (hi : off.toNat + 8 ≤ 1848) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 := by
  rw [frame]
  · apply result_read
    obtain ⟨pos, init, e⟩ := out
    refine ⟨?_, ?_, fun h => ?_⟩
    · simpa using pos.2.field off.toNat 8 hi
    · simpa using init.2.field off.toNat 8 hi
    · simpa using (e h).2.field off.toNat 8 hi
  · intro i h
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The FS canary and return address are readable, unaffected by
output writes and outside the stack frame. The return PC is canonical. -/
def Caller (p : Permissions) (m : Memory) (sp fs err data canary ret : Word) : Prop :=
  UserSpan p.readable (fs + 40) 8 ∧ DisjointRead sp 1848 (fs + 40) 8 ∧
  Outside err data (fs + 40) 8 ∧ readLE m (fs + 40) 8 = canary ∧
  UserSpan p.readable (sp + 1848#64) 8 ∧ Outside err data (sp + 1848#64) 8 ∧
  readLE m (sp + 1848#64) 8 = ret ∧ ret.toNat < 2 ^ 47

/-- The return word begins immediately above the interpreter's frame. -/
theorem ret_apart (sp : Word) : DisjointRead sp 1848 (sp + 1848#64) 8 := by
  have h : DisjointRead (sp + 0#64) 1848 (sp + 1848#64) 8 :=
    DisjointRead.atOffsets sp (by decide)
  simpa using h

private theorem afterOutput {a : Word} (frame : Framed (result err data m) heap sp 1784)
    (safe : DisjointRead sp 1848 a 8) (out : Outside err data a 8) :
    readLE heap a 8 = readLE m a 8 := by
  rw [frame, result_read m out]
  exact fun i hi => le_trans (by decide : 1784 ≤ 1848) (safe i hi)

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

local macro "normBp " bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$bp:term, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

set_option maxHeartbeats 1500000 in
-- Follow the three vector tests, the canary and all six pops through RET.
/-- Both empty vectors skip deallocation. The saved canary matches
the TLS word and the interpreter restores the caller before returning true. -/
theorem cleanup (mapped : Mapped base body heap) (access : UserSpan p.readable sp 1848)
    (stack : r 4 = sp + 1848) (caller : Caller p m sp fs err data canary ret)
    (saved : Saved m sp err canary r) (out : Outputs p sp err data)
    (done : Exit base fs sp err data m ⟨base + 1344, regs, f, heap, fs⟩)
    (ex : UserSpan p.executable base body.size) :
    Returns p ⟨base + 1344, regs, f, heap, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧ t.mem = heap) := by
  obtain ⟨_, _, bp, _, cur, last, yes, vec, frame⟩ := done
  dsimp only at bp cur last yes vec frame
  obtain ⟨tls, safe, outside, value, arg, apart, slot, valid⟩ := caller
  obtain ⟨s5, s15, s14, s13, s12, s3, copy, _⟩ := saved
  change RunToRet (some p) _ _
  have exec : Need (some p) (fun p => UserSpan p.executable base body.size) := Need.some.mpr ex
  x86_block mapped
  rw [cur, last, ite_eq_left (by decide)]
  x86_block mapped
  rw [last, ite_eq_left (by decide)]
  x86_block mapped
  normBp bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [vec, ite_eq_left (by decide)]
  x86_block mapped
  normBp bp
  refine ⟨Spend.xSlot access (by decide), tls, ?_⟩
  rw [upper out frame _ (by decide) (by decide), copy, afterOutput frame safe outside, value,
    ite_eq_right (by simp)]
  x86_block mapped
  normBp bp
  iterate 6 refine ⟨Spend.xSlot access (by decide), ?_⟩
  refine ⟨arg, ?_⟩
  rw [afterOutput frame (ret_apart sp) apart, slot]
  simp (config := { decide := true }) (disch := decide) only [GetOp.Restored, put_apply,
    ↓reduceIte, upper out frame, stack, yes, BitVec.add_assoc, BitVec.reduceAdd,
    s3, s5, s12, s13, s14, s15, and_true]
  exact valid

end BtcLean.Impl.ISA.X86.Eval
