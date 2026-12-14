import BtcLean.Impl.ISA.X86.EngineTransaction

/-!
  # Returning the initialized engine on x86-64

  With no witness program the constructor skips previous-output
  collection. The epilogue restores the saved frame pointer and
  consumes the original return address.

  Checked claims:
  * The transaction copy and index store complete the engine model.
  * The nil witness program pointer selects a checked return with
    the nonnil engine and a nil error.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (roots withObject txCopy txCopy_framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {sp fs vm pair script len cap main alt ra bp : Word} {s : State} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- With no witness program the constructor returns the engine pointer
and a nil error through the saved return address. -/
theorem leaveSuccess (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine heap)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable vm 440) (frame : UserSpan p.readable sp 296)
    (top : r 4 = sp + 8) (saved : readLE heap (sp + 192#64) 8 = bp)
    (address : readLE heap (sp + 200#64) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (ptr : r 3 = vm) (nil : readLE heap (vm + 392) 8 = 0) :
    RunToRet (some p) ⟨btcdAMD64NewEngineBase + 2063, r, f, heap, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = heap ∧
      t.regs 0 = vm ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [zeroAdd, ptr, nil]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [top, ptr, BitVec.add_assoc, BitVec.reduceAdd, saved, address]
  exact ⟨Spend.xSlot frame (by decide), Spend.xSlot frame (by decide), canonical,
    trivial, rfl, trivial, trivial⟩

/-- The current byte model and both allocations survive to the witness-program test. -/
def ReadyWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  s.pc = btcdAMD64NewEngineBase + 2063 ∧ s.regs 4 = sp + 8 ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 3 = vm ∧ Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- Before the witness-program test, the complete engine model and
the live caller slots are present. -/
def Ready (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  ReadyWith (completed m vm pair script len cap r main alt)
    p live sp fs vm pair m r script len cap main alt s

/-- The transaction and selected input index update the supplied byte
model while preserving the caller slots and both allocations. -/
theorem AtCopyWith.finish {model : Memory}
    (h : AtCopyWith model p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 7)) :
    CheckedArrives p s (ReadyWith (storeLE 8 (txCopy m model vm (r 7)) (vm + 72) (r 6))
      p live sp fs vm pair m r script len cap main alt) := by
  obtain ⟨pc, rs, fl, heap, tls⟩ := s
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, dst, first, second, data⟩ := h
  dsimp only at addr top base thread seg lo hi ptr dst data
  subst pc tls
  obtain ⟨initial, ⟨pc, regs, flags, out, tls⟩, trace, dest, stack, bp, g, segment, l, u,
    reg, mem⟩ :=
    copyTransaction (f := fl) (fs := fs) env src data.engine data.kept data.saved.tx top dst
  dsimp only at dest stack bp g segment l u reg mem
  subst pc out tls
  have copied := data.written (txCopy_framed m heap vm (r 7)) (data.bytes.transaction m (r 7))
  have image := (env.after copied.kept).engine
  obtain ⟨_, t, run, next, sp', bp', g', seg', l', u', p', endMem⟩ :=
    installIndex (f := flags) (fs := fs) image.1 image.2.1 env.read data.engine.2.1 stack
      (reg.trans ptr) copied.saved.index
  refine ⟨initial, t, trace.trans run, next, sp', bp'.trans (bp.trans base),
    g'.trans (g.trans thread), seg', l'.trans (l.trans lo), u'.trans (u.trans hi),
    p', first, second, ?_⟩
  rw [endMem]
  exact copied.written (Framed.write (by decide) (fun _ _ _ => rfl))
    (copied.bytes.store 8 (vm + 72) (r 6))

/-- The transaction and index stores complete the byte model while
preserving the caller frame, script array and saved return link. -/
theorem AtCopy.finish (h : AtCopy p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 7)) :
    CheckedArrives p s (Ready p live sp fs vm pair m r script len cap main alt) :=
  AtCopyWith.finish h env src

/-- The nil-error return retains the supplied engine model and the caller state. -/
def SuccessWith (model : Memory) (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  s.pc = readLE m (r 4) 8 ∧ s.regs 4 = r 4 + 8 ∧ s.regs 5 = r 5 ∧
  s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 0 = vm ∧ vm ≠ 0 ∧ s.regs 3 = 0 ∧ s.regs 1 = 0 ∧
  Allocated p (roots live vm pair) sp main (24 * 1003) ∧
  Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000) ∧
  FrameData p live sp vm pair m r script len cap model s.mem

/-- The engine and nil error return with the caller's frame, goroutine,
segment and zero vector restored. The byte model, script headers and
live caller memory remain available to Execute. -/
def Success (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  SuccessWith (completed m vm pair script len cap r main alt)
    p live sp fs vm pair m r script len cap main alt s

/-- A byte model with no witness program reaches the checked
constructor return with the caller state restored. -/
theorem ReadyWith.finish {model : Memory}
    (h : ReadyWith model p live sp fs vm pair m r script len cap main alt s)
    (absent : readLE model (vm + 392) 8 = 0)
    (env : Setup p live sp m) (stack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    Returns p s (SuccessWith model p live sp fs vm pair m r script len cap main alt) := by
  obtain ⟨pc, rs, fl, heap, tls⟩ := s
  obtain ⟨addr, top, _, thread, seg, lo, hi, ptr, first, second, data⟩ := h
  dsimp only at addr top thread seg lo hi ptr data
  subst pc tls
  have image := (env.after data.kept).engine
  have nil : readLE heap (vm + 392) 8 = 0 :=
    (data.bytes.read 392 8 (by decide)).trans absent
  have saved : readLE heap (sp + 200#64) 8 = readLE m (r 4) 8 := by
    rw [stack]
    exact data.saved.link
  obtain ⟨before, t, run, ret, last, pc', rsp, bp, tg, segment, l, u, mem, result, zero, empty⟩ :=
    leaveSuccess (f := fl) (fs := fs) image.1 image.2.1 data.engine.1.2.1 env.read top
      data.saved.bp saved canonical ptr nil
  exact ⟨before, t, run, ret, last, pc', by rw [rsp, stack, BitVec.add_assoc]; rfl,
    bp, tg.trans thread, segment, l.trans lo, u.trans hi, result, data.engine.1.1, zero,
    empty, first, second, by rw [mem]; exact data⟩

/-- The witness-program test reads zero and the checked return
restores the caller's PC, stack and goroutine. -/
theorem Ready.finish (h : Ready p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (stack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    Returns p s (Success p live sp fs vm pair m r script len cap main alt) :=
  ReadyWith.finish h (completed_noWitness m vm pair script len cap r main alt) env stack canonical

end BtcLean.Impl.ISA.X86.NewEngine
