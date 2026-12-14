import BtcLean.Impl.ISA.X86.ExecuteBaseEnter

/-!
  # The checked x86-64 call to parseBaseSigAndPubkey

  Checked claims:
  * The middle parser spills both argument slices and the engine.
  * Its 112-byte result and +118 link occupy disjoint stack intervals.
  * The original registers are forwarded to the byte parser.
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

/-- The parser saves all seven arguments, clears its result and pushes
the continuation following its call to parseBaseSigAndPubkey. -/
def ValueParserCall (p : Permissions) (sp : Word) (s t : State) : Prop :=
  CheckedTrace p s t ∧ t.pc = btcdAMD64ParseBaseSigAndPubkeyBase ∧
    t.regs 4 = sp ∧ t.regs 5 = sp + 64 ∧ ParserArgs s t ∧
    ∃ heap, Framed (parserSaved s.mem sp s.regs) heap (sp + 80) 112 ∧
      t.mem = storeLE 8 heap sp (btcdAMD64ParseBaseSigVerifierBase + 118)

/-- The actual parser body reaches its byte parser through the guard,
the seven spills and the common record initialization sequence. -/
theorem callValueParser
    (mapped : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (write : UserSpan p.writable sp 808)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 72).toNat)
    (pc : s.pc = btcdAMD64ParseBaseSigVerifierBase) (top : s.regs 4 = sp + 72)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, ValueParserCall p sp s t := by
  obtain ⟨_, u, first, site, rsp, bp, g, tls, l, h, e, a, b, c, x, y, z, saved⟩ :=
    parserStart (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex write guard room top
  rw [← pc] at first
  obtain ⟨_, v, second, next, dst, regs, seg, same⟩ :=
    selectParserRecord (r := u.regs) (f := u.flags) (fs := u.fsBase)
      (Eval.preserve first mapped ex) ex rsp
  rw [← site] at second
  have run := first.trans second
  obtain ⟨w, third, done, keep, base, area⟩ :=
    clearParserAt (Eval.preserve run mapped ex) ex recordCode_eq.2
      (by decide +kernel) (write.field 80 112 (by decide)) next dst
      (regs.1.2.2.2.1.trans (l.trans lo)) (regs.1.2.2.2.2.1.trans (h.trans hi))
  obtain ⟨_, t, last, addr, stack, fp, g', tls', l', h', e', a', b', c', x', y', z', mem⟩ :=
    invokeByteParser (r := w.regs) (f := w.flags) (fs := w.fsBase)
      (Eval.preserve (run.trans third) mapped ex) ex write (by rw [keep, regs.1.1, rsp])
  change w.pc = btcdAMD64ParseBaseSigVerifierBase + 113 at done
  rw [← done] at last
  rw [same, saved] at area
  have start : ParserArgs s u := ⟨g, tls, l, h, e, a, b, c, x, y, z⟩
  have middle : VerifierRegs u.regs w.regs := by rw [keep]; exact regs
  have args := start.trans (middle.arguments (base.trans seg))
  rw [show sp + 0 = sp from BitVec.add_zero _] at stack mem
  exact ⟨t, (run.trans third).trans last, addr, stack, fp.trans (middle.1.2.1.trans bp),
    args.trans ⟨g', tls', l', h', e', a', b', c', x', y', z'⟩, _, area, mem⟩

end BtcLean.Impl.ISA.X86.Execute
