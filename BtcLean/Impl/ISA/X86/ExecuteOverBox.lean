import BtcLean.Impl.ISA.X86.ExecuteOverCount
import BtcLean.Impl.ISA.X86.ExecuteDropRuntime

/-!
  # Returning error 15 to Step on x86-64

  The linked call supplies its own return address and three-word
  error. The existing runtime contract copies the error into a
  nonzero object and preserves the saved slots.

  Checked claims:
  * The opcode method returns the real error interface to Step
    with its parent's stack and base pointer restored.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine (Runtime)
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory}
  {sp fs g : Word} {s t start : State} {respond : State → Option State}

/-- Step receives the copied operation count error with the
new count and the caller slots outside the first 112 bytes intact. -/
def OverBack (protect : Word → Prop) (m : Memory) (sp fs g : Word) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 331 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = sp + 368 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 3) 15 0xacd11f 35 ∧ Preserved protect sp 112 m t.mem

/-- The helper's return and the opcode return reach the
Step continuation with a nonnil error and the caller's frame restored. -/
theorem OverRequest.finish {vm : Word} (req : OverRequest heap sp fs vm g s)
    (run : CheckedTrace p start s) (runtime : Runtime p respond protect start)
    (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (code : Span protect btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (box : Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem)
    (boxEx : UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (table : Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab s.mem)
    (itab : Span protect btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
    (read : UserSpan p.readable sp 440) (link : Span protect (sp + 112) 16)
    (base : readLE (storeLE 8 heap (vm + 376) 202) (sp + 112) 8 = sp + 368)
    (saved : readLE (storeLE 8 heap (vm + 376) 202) (sp + 120) 8 = btcdAMD64EngineStepBase + 331) :
    ∃ t, ViaConversion p protect respond (btcdAMD64ExecuteOpcodeBase + 312) 15 0xacd11f 35 start t ∧
      OverBack protect (storeLE 8 heap (vm + 376) 202) sp fs g t := by
  obtain ⟨pc, top, thread, seg, lo, hi, ty, arg, frame, dest, fields⟩ := req
  rw [← arg] at fields
  rw [← top] at dest
  obtain ⟨back, path, addr, stack, goroutine, segment, low, high, keep, nz, value⟩ :=
    convert runtime run pc box boxEx dest (by rw [top]; exact Spend.xSlot read (by decide))
      lo hi ty (by rw [arg]; exact Spend.xSlot read (by decide)) fields
  have image := keep.mapped code mapped
  have base' := keep.read (link.field 0 8 (by decide))
  have link' := keep.read (link.field 8 8 (by decide))
  rw [BitVec.add_zero] at base'
  rw [BitVec.add_assoc] at link'
  have apart : DisjointRead sp 112 (sp + 120) 8 := by
    have sep : DisjointRead (sp + 0) 112 (sp + 120) 8 := DisjointRead.atOffsets sp (by decide)
    simpa using sep
  have below : DisjointRead sp 112 (sp + 112) 8 := by
    have sep : DisjointRead (sp + 0) 112 (sp + 112) 8 := DisjointRead.atOffsets sp (by decide)
    simpa using sep
  have ra := (frame _ _ apart).trans saved
  rw [top, BitVec.add_assoc] at stack
  have ret := leaveCount (f := back.flags) (fs := back.fsBase) image ex stack
    (base'.trans ((frame _ _ below).trans base)) (link'.trans ra) (by decide) read
  have same :
      (⟨btcdAMD64ExecuteOpcodeBase + 312, back.regs, back.flags, back.mem,
        back.fsBase⟩ : State) = back :=
    by rw [← addr]
  rw [same] at ret
  obtain ⟨_, t, trace, _, last, pc', top', bp, g', fs', l, h, mem, err, obj⟩ := ret
  refine ⟨t, path.append (trace.tail last), pc', top', bp, g'.trans (goroutine.trans thread),
    fs'.trans (segment.trans seg), l.trans low, h.trans high, err, ?_⟩
  rw [mem, obj]
  exact ⟨nz, keep.mapped itab table, value, fun a n safe away =>
    (keep.read safe).trans (frame a n away)⟩

end BtcLean.Impl.ISA.X86.Execute
