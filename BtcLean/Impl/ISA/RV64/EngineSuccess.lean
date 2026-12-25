import BtcLean.Impl.ISA.RV64.EngineTransaction

/-!
  # Returning an initialized engine on RV64

  On the path with no witness program the constructor needs no
  previous-output lookup. It returns the engine and a nil error
  interface, restoring the saved return link and caller stack.

  Checked claims:
  * The checked transaction and index stores produce the final model.
  * The constructor reads the nil witness program pointer from this
    model and returns to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {sp vm pair script len cap main alt ra : Word} {s : State}

/-- With no witness program the constructor returns the engine pointer
and a nil error interface to its caller. -/
theorem leaveSuccess (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine heap)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (read : Span p.readable vm 440) (aligned : vm.toNat % 8 = 0)
    (stack : r 2 = sp) (saved : readLE heap sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) (ptr : r 5 = vm) (nil : readLE heap (vm + 392) 8 = 0) :
    RunToRet (some p) ⟨btcdRV64NewEngineBase + 1550, r, heap⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 200 ∧ t.regs 27 = r 27 ∧ t.mem = heap ∧
      t.regs 10 = vm ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [ptr, nil]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, saved, ptr]
  exact ⟨link, even, rfl, trivial, trivial, rfl, trivial⟩

/-- The supplied engine model survives to the witness-program test. -/
def ReadyWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  s.pc = btcdRV64NewEngineBase + 1550 ∧ s.regs 2 = sp ∧ s.regs 27 = r 27 ∧
  s.regs 5 = vm ∧ Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- Before the witness-program test, the complete engine model and
the live caller slots are present. -/
def Ready (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  ReadyWith (completed m vm pair script len cap r main alt)
    p live sp vm pair m r script len cap main alt s

/-- Copying the transaction and installing the index update only their
fields of the supplied engine model. Both arguments stay in their registers. -/
theorem AtCopyWith.finishArgs {model : Memory}
    (h : AtCopyWith model p live sp vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 13)) :
    CheckedArrives p s (fun t => ReadyWith (storeLE 8 (txCopy m model vm (r 13)) (vm + 72) (r 14))
      p live sp vm pair m r script len cap main alt t ∧ t.regs 10 = r 13 ∧ t.regs 11 = r 14) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, top, thread, dst, first, second, data⟩ := h
  dsimp only at addr top thread dst data
  subst pc
  obtain ⟨⟨pc, regs, out⟩, trace, dest, stack, g, mem, src10⟩ :=
    copyTransaction env src data.engine data.kept data.saved.tx top dst
  dsimp only at dest stack g mem src10
  subst pc out
  have copied := data.written (txCopy_framed m heap vm (r 13)) (data.bytes.transaction m (r 13))
  have image := (env.after copied.kept).engine
  obtain ⟨t, run, next, sp', g', ptr, endMem, r10, r11⟩ := installIndex image.1 image.2.1 env.read
    env.aligned data.engine.2.1 data.engine.2.2.1 stack copied.vmSlot copied.saved.index
  refine ⟨t, trace.trans run, ⟨next, sp', g'.trans (g.trans thread), ptr, first, second, ?_⟩,
    r10.trans src10, r11⟩
  rw [endMem]
  exact copied.written (Framed.write (by decide) (fun _ _ _ => rfl))
    (copied.bytes.store 8 (vm + 72) (r 14))

/-- The transaction and index stores update only their fields of the model. -/
theorem AtCopyWith.finish {model : Memory}
    (h : AtCopyWith model p live sp vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 13)) :
    CheckedArrives p s (ReadyWith (storeLE 8 (txCopy m model vm (r 13)) (vm + 72) (r 14))
      p live sp vm pair m r script len cap main alt) :=
  let ⟨t, run, ready, _⟩ := h.finishArgs env src
  ⟨t, run, ready⟩

/-- The transaction and index stores complete the byte model while
preserving the caller frame, script array and saved return link. -/
theorem AtCopy.finish (h : AtCopy p live sp vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 13)) :
    CheckedArrives p s (Ready p live sp vm pair m r script len cap main alt) :=
  AtCopyWith.finish h env src

/-- The nil-error return retains the supplied engine model and the caller state. -/
def SuccessWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  s.pc = r 1 ∧ s.regs 2 = r 2 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm ∧ vm ≠ 0 ∧
  s.regs 11 = 0 ∧ s.regs 12 = 0 ∧ Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- The engine and nil error are returned with the caller's SP and g.
The entire byte model, both script headers and the live caller memory
are available for the subsequent Execute call. -/
def Success (p : Permissions) (live : Word → Prop) (sp vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  SuccessWith (completed m vm pair script len cap r main alt)
    p live sp vm pair m r script len cap main alt s

/-- A byte model with no witness program reaches the checked constructor
return with the caller state restored. -/
theorem ReadyWith.finish {model : Memory}
    (h : ReadyWith model p live sp vm pair m r script len cap main alt s)
    (absent : readLE model (vm + 392) 8 = 0)
    (env : Setup p live sp m) (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1) :
    Returns p s (SuccessWith model p live sp vm pair m r script len cap main alt) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, top, thread, ptr, first, second, data⟩ := h
  dsimp only at addr top thread ptr data
  subst pc
  have image := (env.after data.kept).engine
  have nil : readLE heap (vm + 392) 8 = 0 :=
    (data.bytes.read 392 8 (by decide)).trans absent
  have link : DataAccess p.readable sp 8 :=
    ⟨env.aligned, by simpa using env.read.field 0 8 (by decide)⟩
  have saved : readLE heap sp 8 = r 1 := by simpa using data.saved.link
  obtain ⟨before, t, run, ret, last, pc', rsp, tg, mem, result, zero, empty⟩ :=
    leaveSuccess image.1 image.2.1 data.engine.1.2.1 data.engine.2.2.1 top saved even link ptr nil
  exact ⟨before, t, run, ret, last, pc', rsp.trans stack.symm, tg.trans thread, result,
    data.engine.1.1, zero, empty, first, second, by rw [mem]; exact data⟩

/-- The witness-program test reads zero and the actual return
instruction restores the caller's PC, SP and goroutine. -/
theorem Ready.finish (h : Ready p live sp vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1) :
    Returns p s (Success p live sp vm pair m r script len cap main alt) :=
  ReadyWith.finish h (completed_noWitness m vm pair script len cap r main alt) env stack even

end BtcLean.Impl.ISA.RV64.NewEngine
