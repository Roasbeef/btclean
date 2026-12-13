import BtcLean.Impl.ISA.X86.ExecuteDropBox

/-!
  # A checked x86-64 conversion of a Script error

  The constructor's conversion contract applies to each reached
  convT call. The runtime copies any three-word error and returns
  to the address it reads on the stack. The surrounding instructions
  determine which error is copied and how the caller uses it.

  Checked claims:
  * A mapped conversion with readable arguments returns its copy
    to the actual link, preserving the supplied live bytes.
  * The count-zero DropN call returns error 28 to Step and restores
    its frame pointer and the Go zero register.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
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

/-- The linked method, runtime entry and table for the returned interface. -/
structure DropImages (p : Permissions) (live : Word → Prop) (old : Word) (m : Memory) : Prop where
  /-- The alternate stack drop method is executable. -/
  method : Loaded live old m btcdAMD64DropNBase btcdAMD64DropN
    (UserSpan p.executable btcdAMD64DropNBase btcdAMD64DropN.size)
  /-- The external transition starts at the pinned conversion code. -/
  convert : Loaded live old m btcdAMD64ConvTBase btcdAMD64ConvT
    (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)
  /-- The error table supplies the type pointer. -/
  table : Loaded live old m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
    (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)

/-- A checked trace surrounds a single mapped conversion. The
helper reads a stack link and copies the supplied error. -/
def ViaConversion (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (link code ptr len : Word) (start stop : State) : Prop :=
  ∃ call back, CheckedTrace p start call ∧ call.pc = btcdAMD64ConvTBase ∧
    Mapped btcdAMD64ConvTBase btcdAMD64ConvT call.mem ∧
    UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size ∧
    readLE call.mem (call.regs 4) 8 = link ∧ UserSpan p.readable (call.regs 4) 8 ∧
    call.regs 0 = errorType btcdAMD64ErrorITab ∧ UserSpan p.readable (call.regs 3) 24 ∧
    Spend.ErrorAt call.mem (call.regs 3) code ptr len ∧
    respond call = some back ∧ Next.Resumes protect call back ∧
    Spend.Copies protect (fun a => a.toNat < 2 ^ 47 ∧ p.readable a) call.mem back.mem
      (call.regs 4) (call.regs 3) (back.regs 0) ∧ CheckedTrace p back stop

/-- Appending checked instructions after the conversion adds no runtime calls. -/
theorem ViaConversion.append {link code ptr len : Word}
    (path : ViaConversion p protect respond link code ptr len start s)
    (run : CheckedTrace p s t) : ViaConversion p protect respond link code ptr len start t := by
  obtain ⟨call, back, before, addr, mapped, ex, pc, slot, ty, read, fields,
    ret, abi, copy, tail⟩ := path
  exact ⟨call, back, before, addr, mapped, ex, pc, slot, ty, read, fields,
    ret, abi, copy, tail.trans run⟩

/-- A successful conversion returns a nonzero pointer to the copied
error and pops the return address that was passed on the stack. -/
theorem convert {link code ptr len : Word}
    (runtime : Runtime p respond protect start) (run : CheckedTrace p start s)
    (pc : s.pc = btcdAMD64ConvTBase) (image : Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem)
    (ex : UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (ra : readLE s.mem (s.regs 4) 8 = link) (slot : UserSpan p.readable (s.regs 4) 8)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (ty : s.regs 0 = errorType btcdAMD64ErrorITab) (read : UserSpan p.readable (s.regs 3) 24)
    (fields : Spend.ErrorAt s.mem (s.regs 3) code ptr len) :
    ∃ t, ViaConversion p protect respond link code ptr len start t ∧
      t.pc = link ∧ t.regs 4 = s.regs 4 + 8 ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ Keeps protect s.mem t.mem ∧
      t.regs 0 ≠ 0 ∧ Spend.ErrorAt t.mem (t.regs 0) code ptr len := by
  obtain ⟨t, response, abi, copy⟩ := runtime s run pc image ty read slot lo hi
  refine ⟨t, ⟨s, t, run, pc, image, ex, ra, slot, ty, read, fields, response, abi, copy, .refl⟩, ?_⟩
  obtain ⟨addr, top, _, thread, seg, low, high, kept⟩ := abi
  exact ⟨addr.trans ra, top, thread, seg, low.trans lo, high.trans hi, kept,
    copy.1.1, copy.fields fields⟩

/-- Step resumes with the boxed error and protected reads outside
the first 120 bytes of the shared frame intact. -/
def Dropped (protect : Word → Prop) (m : Memory) (sp fs g : Word) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase + 453 ∧ t.regs 4 = sp + 128 ∧ t.regs 5 = sp + 368 ∧
  t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 3) 28 0xad7d6f 46 ∧ Preserved protect sp 120 m t.mem

/-- The helper's return and the checked DropN epilogue reach the
Step continuation with a nonnil error and the caller's frame restored. -/
theorem DropRequest.finish (req : DropRequest heap sp fs (sp + 368) g s)
    (run : CheckedTrace p start s) (runtime : Runtime p respond protect start)
    (mapped : Mapped btcdAMD64DropNBase btcdAMD64DropN s.mem)
    (ex : UserSpan p.executable btcdAMD64DropNBase btcdAMD64DropN.size)
    (code : Span protect btcdAMD64DropNBase btcdAMD64DropN.size)
    (box : Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem)
    (boxEx : UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)
    (table : Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab s.mem)
    (itab : Span protect btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
    (read : UserSpan p.readable sp 440) (link : Span protect (sp + 112) 16)
    (saved : readLE heap (sp + 120) 8 = btcdAMD64EngineStepBase + 453) :
    ∃ t, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 start t ∧
      Dropped protect heap sp fs g t := by
  obtain ⟨pc, top, thread, seg, lo, hi, ty, arg, frame, dest, base, fields⟩ := req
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
  have apart : DisjointRead sp 120 (sp + 120) 8 := by
    have sep : DisjointRead (sp + 0) 120 (sp + 120) 8 := DisjointRead.atOffsets sp (by decide)
    simpa using sep
  have ra := (frame _ _ apart).trans saved
  rw [top, BitVec.add_assoc] at stack
  have ret := leaveDrop (f := back.flags) (fs := back.fsBase) image ex stack
    (base'.trans base) (link'.trans ra) (by decide) read
  have same :
      (⟨btcdAMD64DropNBase + 76, back.regs, back.flags, back.mem, back.fsBase⟩ : State) = back :=
    by rw [← addr]
  rw [same] at ret
  obtain ⟨_, t, trace, _, last, pc', top', bp, g', fs', l, h, mem, err, obj⟩ := ret
  refine ⟨t, path.append (trace.tail last), pc', top', bp, g'.trans (goroutine.trans thread),
    fs'.trans (segment.trans seg), l.trans low, h.trans high, err, ?_⟩
  rw [mem, obj]
  exact ⟨nz, keep.mapped itab table, value, fun a n safe away =>
    (keep.read safe).trans (frame a n away)⟩

end BtcLean.Impl.ISA.X86.Execute
