import BtcLean.Impl.ISA.X86.EvalDeletionByte

/-!
  # All retained bytes in the copy loop

  Each iteration appends a prefix of the same source fragment.
  The separation and length bounds let us reuse Core.Copy.Prefix
  across its byte-by-byte writes.

  Checked claims:
  * The loop exits at +257 with the requested width copied in order.
  * The register state needed for comparisons survives each iteration.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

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

/-- The indexed loop copies the requested prefix and preserves the
original bounds, pattern pointer and running number of matches. -/
theorem retainCopy {k : Nat} (pos : 0 < n) (bound : n ≤ 25) (take : k ≤ n)
    (code : Mapped base coreAMD64FindAndDelete s.mem)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (pc : s.pc = base + 240) (src : s.regs 3 = data) (dest : s.regs 11 = atByte)
    (zero : s.regs 0 = 0) (count : s.regs 12 = word n)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable atByte n)
    (apart : DisjointRead atByte n data n) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + (if k = n then 257 else 240) ∧
      t.fsBase = s.fsBase ∧ t.regs 4 = s.regs 4 ∧ t.regs 3 = data ∧
      t.regs 11 = atByte ∧ t.regs 0 = word k ∧ t.regs 12 = word n ∧
      t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15 ∧
      Copy.Prefix s.mem t.mem data atByte n k := by
  induction k with
  | zero =>
    rw [ite_eq_right (by omega)]
    exact ⟨s, .refl, pc, rfl, rfl, src, dest, zero, count, rfl, rfl, rfl, Copy.start⟩
  | succ i ih =>
    obtain ⟨u, path, site, tls, top, first, dst, index, size, gone, pat, stop, copied⟩ :=
      ih (by omega)
    rw [ite_eq_right (by omega)] at site
    have loaded := copied.1.mapped (Payload.textAway write ex) code
    obtain ⟨_, t, steps, next, fs, mem, stack, from', into, idx, len, g, q, hi⟩ :=
      retainByte (f := u.flags) (fs := u.fsBase) loaded ex first dst index size
        read write bound take
    rw [← site] at steps
    refine ⟨t, path.trans steps, next, fs.trans tls, stack.trans top, from', into, idx,
      len, g.trans gone, q.trans pat, hi.trans stop, ?_⟩
    rw [mem]
    exact copied.advance apart (by omega) take

end BtcLean.Impl.ISA.X86.Eval.Deletion
