import BtcLean.Impl.ISA.X86.ExecuteBasePrepare

/-!
  # The checked x86-64 call to parseBaseSigVerifier

  Checked claims:
  * All six slice words, the engine and the Go thread survive the prologue.
  * The saved pointers, frame and new return link occupy their actual slots.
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

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

variable {s t u v : State}

/-- The verifier's register arguments exclude scratch registers, RSP and BP. -/
def ParserArgs (s t : State) : Prop :=
  t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧
  t.regs 47 = s.regs 47 ∧ t.regs 9 = s.regs 9 ∧
  t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 ∧ t.regs 1 = s.regs 1 ∧
  t.regs 7 = s.regs 7 ∧ t.regs 6 = s.regs 6 ∧ t.regs 8 = s.regs 8

/-- Passing the same arguments through two calls preserves the actual ABI. -/
theorem ParserArgs.trans (a : ParserArgs s t) (b : ParserArgs t u) : ParserArgs s u := by
  obtain ⟨g, fs, lo, hi, vm, a0, a1, a2, b0, b1, b2⟩ := a
  simpa only [ParserArgs, g, fs, lo, hi, vm, a0, a1, a2, b0, b1, b2] using b

/-- All register arguments are invariant across the checked initialization. -/
theorem VerifierRegs.arguments (regs : VerifierRegs s.regs t.regs)
    (tls : t.fsBase = s.fsBase) : ParserArgs s t := by
  obtain ⟨⟨_, _, g, l, h, e, a, b, c⟩, x, y, z⟩ := regs
  exact ⟨g, tls, l, h, e, a, b, c, x, y, z⟩

/-- The first parser is invoked with both original slices. The two areas
written by the clears are separate from the saved BP and both input pointers. -/
def BaseParserCall (p : Permissions) (sp : Word) (s t : State) : Prop :=
  CheckedTrace p s t ∧ t.pc = btcdAMD64ParseBaseSigVerifierBase ∧
    t.regs 4 = sp + 72 ∧ t.regs 5 = sp + 472 ∧ ParserArgs s t ∧
    ∃ heap tmp, Framed (baseSaved s.mem sp s.regs) heap (sp + 488) 288 ∧
      Framed heap tmp (sp + 360) 112 ∧
      t.mem = storeLE 8 tmp (sp + 72) (btcdAMD64NewBaseSigVerifierBase + 143)

/-- The checked guard, spills and both clears reach the actual first parser. -/
theorem callBaseParser
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (write : UserSpan p.writable sp 808)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 208).toNat)
    (pc : s.pc = btcdAMD64NewBaseSigVerifierBase) (top : s.regs 4 = sp + 480)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, BaseParserCall p sp s t := by
  obtain ⟨_, u, first, site, rsp, bp, g, tls, l, h, e, a, b, c, x, y, z, ptr, count, saved⟩ :=
    baseStart (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex write guard room top
  rw [← pc] at first
  obtain ⟨v, second, done, args, seg, heap, lower, area⟩ :=
    prepareBase (Eval.preserve first mapped ex) ex write site rsp ptr count
      (l.trans lo) (h.trans hi)
  have run := first.trans second
  obtain ⟨_, t, last, next, stack, base, g', tls', l', h', e', a', b', c', x', y', z', mem⟩ :=
    invokeBaseParser (r := v.regs) (f := v.flags) (fs := v.fsBase) (Eval.preserve run mapped ex)
      ex write (args.1.1.trans rsp)
  rw [← done] at last
  rw [saved] at lower
  have start : ParserArgs s u := ⟨g, tls, l, h, e, a, b, c, x, y, z⟩
  exact ⟨t, run.trans last, next, stack, base.trans (args.1.2.1.trans bp),
    (start.trans (args.arguments seg)).trans ⟨g', tls', l', h', e', a', b', c', x', y', z'⟩,
    heap, _, lower, area, mem⟩

end BtcLean.Impl.ISA.X86.Execute
