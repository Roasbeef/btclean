import BtcLean.Impl.ISA.X86.VerifyCopyResponse

/-!
  # From the first interpreter return to the second P2SH allocation

  Core needs room for one copied header and the byte held by the
  original element. Only the reached header allocation is external
  in the path to the second request.

  Checked claims:
  * A verified one-item source and enabled P2SH bit lead to a mapped
    one-byte request with the destination cleared and source intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

/-- The return state at offset 324 holds a single vector header with
exactly one allocated byte. P2SH is enabled in the saved flags. -/
def CopyStart (base sp buf src : Word) (s : State) : Prop :=
  s.pc = base + 324 ∧ s.regs 4 = sp + 1856 ∧ s.regs 5 = sp + 2624 ∧ s.regs 0 = 1 ∧
    (readLE s.mem (sp + 1960#64) 4).truncate 32 &&& 1 = 1 ∧
    Output.Header s.mem (sp + 1984) src (src + 24) (src + 24) ∧
    Output.Header s.mem src buf (buf + 1) (buf + 1)

/-- On reaching the second allocator the callee-saved registers name
the input, destination, payload length and status pointer. -/
def CopyPending (p : Permissions) (live : Word → Prop)
    (base sp buf src dst : Word) (s t : State) : Prop :=
  CopyCall p base sp 1342 1 t ∧ t.fsBase = s.fsBase ∧ t.regs 5 = sp + 2624 ∧
    t.regs 15 = s.regs 15 ∧ t.regs 3 = src ∧ t.regs 13 = dst ∧ t.regs 14 = dst ∧
    t.regs 12 = 1 ∧ Output.Header t.mem dst 0 0 0 ∧
    CopyFields live sp buf src s.mem t.mem

variable {p : Permissions} {live : Word → Prop} {base sp buf src dst : Word}
  {s : State} {response : State → Option State}

/-- The actual 24-byte request at the mapped operator new entry and
its response establish the state for the checked payload request. -/
theorem reachCopyPayload (env : CopyResources p live base sp buf src)
    (mapped : Mapped base verdictCode s.mem)
    (alloc : Mapped (base + 0x2cf370) coreAMD64OperatorNew s.mem)
    (input : CopyStart base sp buf src s)
    (runtime : CopyRuntime p live response base sp buf src s) :
    ∃ dst call, ViaCopyVector p live response base sp buf src dst s call ∧
      CopyPending p live base sp buf src dst s call := by
  obtain ⟨pc, r, f, m, fs⟩ := s
  obtain ⟨start, top, bp, yes, bit, header, item⟩ := input
  dsimp only at start top bp yes bit header item mapped alloc
  subst pc
  have stop := header.2.1
  rw [BitVec.add_assoc] at stop
  obtain ⟨_, call, run, target, segment, stack, frame, error, old, arg, link, slot,
    bound, size, flag, kept⟩ :=
    requestStackCopy (f := f) (fs := fs) (depth := 1) mapped
      (stackPrefix (env.safe env.ex) (by decide)) env.read env.write top bp yes bit
      (by decide) (by decide) header.1 stop env.target env.ex
  have code : Mapped call.pc coreAMD64OperatorNew call.mem := by
    rw [target]
    exact Eval.preserve run alloc env.entry
  have ex : UserSpan p.executable call.pc coreAMD64OperatorNew.size := by
    rw [target]
    exact env.entry
  have fields : CopyFields live sp buf src m call.mem :=
    ⟨bound, size, flag, Heap.of_framed kept⟩
  obtain ⟨⟨next, rs, g, heap, tls⟩, first, back, fresh⟩ :=
    runtime.1 call run ⟨target, code, ex, stack, by rw [stack]; exact env.aligned, slot, link, arg⟩
  have ret := back.1.trans link
  have seg := back.2.2.1.trans segment
  dsimp only at ret seg fresh
  subst next tls
  have after : CopyFields live sp buf src m heap :=
    fields.after env.frame (afterCopyCall back)
  have stack' : rs 4 = sp + 1872 := by
    have h := back.2.1
    rw [stack, BitVec.add_assoc] at h
    exact h
  have ptr : rs 3 = src := (back.2.2.2.1 3 (by decide)).trans old
  have contents := after.source env item
  obtain ⟨_, u, path, pc, thread, rsp, rbp, err, source, dest, vec, n, count, ra, read, mem⟩ :=
    requestCopyPayload (f := g) (fs := fs) (n := 1) (buf := buf)
      (after.mapped env env.body env.ex mapped) env.read env.write stack'
      ((back.2.2.2.1 5 (by decide)).trans frame)
      (by rw [after.1, ptr]; simp) (by rw [ptr]; exact env.item.1.2.1)
      fresh.2.1 (by decide) (by decide) (by rw [ptr]; exact contents.1)
      (by rw [ptr]; exact contents.2.1) env.target env.ex
  have result : CopyFields live sp buf src m u.mem := by
    rw [mem]
    exact after.clear env fresh
  have outside := fresh.apart (sourceSpan env.frame)
  refine ⟨rs 0, u, ⟨⟨call, _, run, target, code, ex, stack, by rw [stack] at link; exact link,
    arg, first, back, rfl, path⟩, fresh⟩, ⟨pc, ?_, ?_, rsp, by rw [rsp]; exact env.aligned,
    read, ra, count⟩, thread, rbp, err.trans ((back.2.2.2.1 15 (by decide)).trans error),
    source.trans ptr, dest, vec, n, ?_, result⟩
  · rw [pc]
    exact result.mapped env env.alloc env.entry alloc
  · rw [pc]
    exact env.entry
  · rw [mem]
    exact copyCleared (outside.flip.storeField 1864 8 (by decide))

end BtcLean.Impl.ISA.X86.Verify
