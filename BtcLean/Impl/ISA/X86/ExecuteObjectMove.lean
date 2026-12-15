import BtcLean.Impl.ISA.X86.ExecuteObjectTest

/-!
  # The x86-64 CHECKSIG verifier and its error test

  Checked claims:
  * Both full copies and the conditional jumps execute from the
    constructor's return link with the original error in AX and BX.
  * The active verifier, saved engine and signature length remain
    available in the reached handler state.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

/-- The handler copies the returned object to the upper temporary
and then copies that temporary to the active verifier. -/
def verifierMoves (m : Memory) (sp : Word) : Memory :=
  copyFields (copyFields m sp (sp + 728) 36) (sp + 728) (sp + 424) 36

/-- The two destination objects occupy a 592-byte range in this
frame. All bytes outside that range retain their original contents. -/
theorem verifierMoves_framed (m : Memory) (sp : Word) :
    Framed m (verifierMoves m sp) (sp + 424) 592 := by
  intro x n gap
  have first : DisjointRead (sp + 728) 288 x n := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using! gap.storeField 304 288 (by decide)
  have last : DisjointRead (sp + 424) 288 x n := fun j hj => le_trans (by decide) (gap j hj)
  exact (copyFields_span _ _ _ 36 36 le_rfl (by decide) _ _ last).trans
    (copyFields_span _ _ _ 36 36 le_rfl (by decide) _ _ first)

/-- CHECKSIG reaches the verify setup or the error path by the actual
interface tag after both copies. The engine and length are reloaded
from their still-live slots, outside the two write regions. -/
theorem copiedResult
    (code : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (pc : s.pc = btcdAMD64OpcodeCheckSigBase + 2010) (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 1104) (write : UserSpan p.writable sp 1016) :
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64OpcodeCheckSigBase + (if s.regs 0 = 0 then 2318 else 2214) ∧
      t.mem = verifierMoves s.mem sp ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = sp ∧ t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧
      t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.regs 9 = readLE s.mem (sp + 1096) 8 ∧ t.regs 3 = readLE s.mem (sp + 352) 8 ∧
      t.regs 7 = s.regs 0 ∧ t.regs 6 = s.regs 3 := by
  have sources : UserSpan p.readable sp 1016 := by simpa using read.field 0 1016 (by decide)
  obtain ⟨u, path, next, mem, fs, keep⟩ :=
    moveObject false code ex pc top sources write
  obtain ⟨v, path', branch, heap, base, regs⟩ :=
    moveObject true (Eval.preserve path code ex) ex next (keep.1.trans top) sources write
  have trace := path.trans path'
  obtain ⟨a, b, g, lo, hi, tag, ptr⟩ := keep.trans regs
  obtain ⟨_, t, step, addr, same, seg, stack, bp, thread, low, high, engine, len, ret⟩ :=
    objectBranch (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve trace code ex) ex (a.trans top) read
  change v.pc = btcdAMD64OpcodeCheckSigBase + 2187 at branch
  rw [← branch] at step
  change u.mem = copyFields s.mem (sp + 0) (sp + 728) 36 at mem
  rw [show sp + 0 = sp from BitVec.add_zero sp] at mem
  rw [mem] at heap
  rw [tag] at addr
  change v.mem = verifierMoves s.mem sp at heap
  have frame : Framed s.mem v.mem (sp + 424) 592 := by
    rw [heap]
    exact verifierMoves_framed s.mem sp
  exact ⟨t, trace.trans step, addr, same.trans heap, seg.trans (base.trans fs), stack,
    bp.trans b, thread.trans g, low.trans lo, high.trans hi,
    engine.trans (frame _ _ (.atOffsets sp (by decide))),
    len.trans (frame _ _ (.atOffsets sp (by decide))),
    ret.1.trans tag, ret.2.trans ptr⟩

end BtcLean.Impl.ISA.X86.Execute
