import BtcLean.Impl.ISA.X86.EvalSignatureRelocated

/-!
  # The checked prevector header transfer

  The successful allocation supplies the pointer, and R12 holds
  the width read from the inline object. Control rejoins at +173
  after one or two stores to the new allocation.

  Checked claims:
  * Every permitted width reaches the publication block.
  * The resulting memory contains exactly the original header.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The short-copy branch takes one or two stores to transfer the
header to the allocated destination while preserving all saved registers. -/
theorem resizeTransfer
    (code : Mapped base coreAMD64PrevectorChange s.mem)
    (ex : UserSpan p.executable base coreAMD64PrevectorChange.size)
    (pc : s.pc = base + 128) (dst : s.regs 0 = data) (fresh : data ≠ 0)
    (obj : s.regs 3 = script) (old : s.regs 12 = word h)
    (read : UserSpan p.readable script h) (write : UserSpan p.writable data h)
    (apart : DisjointRead data h script h) (pos : 0 < h) (small : h ≤ 3) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + 173 ∧ t.fsBase = s.fsBase ∧
      Copy.Prefix s.mem t.mem script data h h ∧ ∀ j, j ≠ 1 → j ≠ 2 → t.regs j = s.regs j := by
  obtain ⟨_, u, start, atByte, tls, mem, regs⟩ :=
    resizeSmall (fs := s.fsBase) (f := s.flags) code ex (dst ▸ fresh) old pos small
  rw [← pc] at start
  have path : CheckedTrace p s u := start
  have readOne : UserSpan p.readable script 1 := by simpa using read.field 0 1 pos
  have writeOne : UserSpan p.writable data 1 := by simpa using write.field 0 1 pos
  obtain ⟨_, v, putByte, branch, fs, first, held⟩ :=
    resizeFirst (fs := u.fsBase) (f := u.flags) (preserve path code ex) ex
      (r := u.regs) (by rw [regs, dst]) (by rw [regs, obj]) (by rw [regs, old])
      readOne writeOne pos small
  rw [← atByte] at putByte
  have trace : CheckedTrace p s v := path.trans putByte
  have keep (j : Nat) (ne : j ≠ 2) : v.regs j = s.regs j := by rw [held j ne, regs]
  have moved := relocated_prefix s.mem apart pos small
  by_cases one : h = 1
  · rw [ite_eq_left one] at branch
    refine ⟨v, trace, branch, fs.trans tls, ?_, fun j _ hj => keep j hj⟩
    rw [first, mem]
    rwa [relocated, ite_eq_left one] at moved
  rw [ite_eq_right one] at branch
  obtain ⟨_, t, putWord, done, last, heap, saved⟩ :=
    resizeWord (fs := v.fsBase) (f := v.flags) (preserve trace code ex) ex
      ((keep 0 (by decide)).trans dst) ((keep 3 (by decide)).trans obj)
      ((keep 12 (by decide)).trans old) read write (by omega) small
  rw [← branch] at putWord
  refine ⟨t, trace.trans putWord, done, last.trans (fs.trans tls), ?_,
    fun j a b => (saved _ a b).trans (keep j b)⟩
  rw [heap, first, mem]
  rwa [relocated, ite_eq_right one] at moved

end BtcLean.Impl.ISA.X86.Eval.Signature
