import BtcLean.Impl.ISA.RV64.ExecuteDropBox

/-!
  # A checked RV64 call to box a Script error

  The conversion contract copies three words without inspecting
  the error code. It preserves the specified live bytes and returns
  to the link in x1. Both the ignored DropN error and the final
  false-stack error use this ABI.

  Checked claims:
  * A reached call has a finite return under the copy contract.
  * DropN returns the boxed error 28 and preserves all protected
    reads outside its own frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State}

/-- The linked DropN entry, conversion stub, conversion code
and concrete error table for an Execute invocation. -/
structure DropImages (p : Permissions) (live : Word → Prop) (old : Word) (m : Memory) : Prop where
  /-- The alternate stack drop method is executable. -/
  method : Loaded live old m btcdRV64DropNBase btcdRV64DropN
    (TextAccess p btcdRV64DropNBase btcdRV64DropN.size)
  /-- The linker stub is executable. -/
  jump : Loaded live old m btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
    (TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
  /-- The external transition starts at the pinned conversion code. -/
  convert : Loaded live old m btcdRV64ConvTBase btcdRV64ConvT
    (TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size)
  /-- The error table supplies the type pointer. -/
  table : Loaded live old m btcdRV64ErrorITabBase btcdRV64ErrorITab
    (Span p.readable btcdRV64ErrorITabBase btcdRV64ErrorITab.size)

/-- The single runtime call has a mapped entry and readable source.
The response copies the words and resumes at the actual link. -/
def ViaConversion (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (link code ptr len : Word) (start stop : State) : Prop :=
  ∃ call back, CheckedTrace p start call ∧ call.pc = btcdRV64ConvTBase ∧
    Mapped btcdRV64ConvTBase btcdRV64ConvT call.mem ∧
    TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size ∧
    call.regs 1 = link ∧ call.regs 10 = errorType btcdRV64ErrorITab ∧
    Span p.readable (call.regs 11) 24 ∧ Spend.ErrorAt call.mem (call.regs 11) code ptr len ∧
    respond call = some back ∧ Next.Resumes protect call back ∧
    Spend.Copies protect p.readable call.mem back.mem (call.regs 2) (call.regs 11) (back.regs 10) ∧
    CheckedTrace p back stop

/-- A further checked segment introduces no extra runtime calls. -/
theorem ViaConversion.append {link code ptr len : Word}
    (path : ViaConversion p protect respond link code ptr len start s)
    (run : CheckedTrace p s t) : ViaConversion p protect respond link code ptr len start t := by
  obtain ⟨call, back, before, addr, mapped, ex, pc, ty, read, fields, ret, abi, copy, tail⟩ := path
  exact ⟨call, back, before, addr, mapped, ex, pc, ty, read, fields, ret, abi, copy, tail.trans run⟩

/-- The runtime copies the reached three-word object and restores
the actual caller, keeping the supplied live bytes intact. -/
theorem convert {link code ptr len : Word}
    (runtime : Runtime p respond protect start) (run : CheckedTrace p start s)
    (pc : s.pc = btcdRV64ConvTBase) (image : Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem)
    (ex : TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size)
    (ra : s.regs 1 = link) (ty : s.regs 10 = errorType btcdRV64ErrorITab)
    (read : Span p.readable (s.regs 11) 24)
    (fields : Spend.ErrorAt s.mem (s.regs 11) code ptr len) :
    ∃ t, ViaConversion p protect respond link code ptr len start t ∧
      t.pc = link ∧ t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧
      Keeps protect s.mem t.mem ∧ t.regs 10 ≠ 0 ∧ Spend.ErrorAt t.mem (t.regs 10) code ptr len := by
  obtain ⟨t, response, abi, copy⟩ := runtime s run pc image ty read
  exact ⟨t, ⟨s, t, run, pc, image, ex, ra, ty, read, fields, response, abi, copy, .refl⟩,
    abi.1.trans ra, abi.2.1, abi.2.2.1, abi.2.2.2, copy.1.1, copy.fields fields⟩

/-- The checked DropN result returns to Step with error 28.
Only its local stack and unprotected memory can have changed. -/
def Dropped (protect : Word → Prop) (m : Memory) (sp g : Word) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 292 ∧ t.regs 2 = sp + 56 ∧ t.regs 27 = g ∧
  t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 11) 28 0x5b0457 46 ∧ Preserved protect sp 56 m t.mem

/-- The checked DropN call and response box the local error and retire
the return instruction to Step. -/
theorem DropRequest.finish
    (req : DropRequest heap sp (btcdRV64EngineStepBase + 292) g s)
    (run : CheckedTrace p start s) (runtime : Runtime p respond protect start)
    (mapped : Mapped btcdRV64DropNBase btcdRV64DropN s.mem)
    (ex : TextAccess p btcdRV64DropNBase btcdRV64DropN.size)
    (code : Span protect btcdRV64DropNBase btcdRV64DropN.size)
    (box : Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem)
    (boxEx : TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size)
    (table : Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab s.mem)
    (itab : Span protect btcdRV64ErrorITabBase btcdRV64ErrorITab.size)
    (read : Span p.readable sp 56) (align : sp.toNat % 8 = 0)
    (link : Span protect sp 8) :
    ∃ t, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start t ∧
      Dropped protect heap sp g t := by
  obtain ⟨pc, dest, top, thread, ty, arg, frame, saved, fields⟩ := req
  rw [← arg] at fields
  obtain ⟨back, path, addr, stack, goroutine, keep, nz, value⟩ :=
    convert runtime run pc box boxEx dest ty
      (by rw [arg]; exact read.field 32 24 (by decide)) fields
  have image := keep.mapped code mapped
  have caller : DataAccess p.readable sp 8 :=
    ⟨align, by simpa using read.field 0 8 (by decide)⟩
  have ret := leaveDrop image ex (stack.trans top) ((keep.read link).trans saved) (by decide) caller
  have same : (⟨btcdRV64DropNBase + 82, back.regs, back.mem⟩ : State) = back := by
    rw [← addr]
  rw [same] at ret
  obtain ⟨_, t, trace, _, last, pc', top', g', mem, err, obj⟩ := ret
  refine ⟨t, path.append (trace.tail last), pc', top', g'.trans (goroutine.trans thread), err, ?_⟩
  rw [mem, obj]
  exact ⟨nz, keep.mapped itab table, value, fun a n safe apart =>
    (keep.read safe).trans (frame a n apart)⟩

end BtcLean.Impl.ISA.RV64.Execute
