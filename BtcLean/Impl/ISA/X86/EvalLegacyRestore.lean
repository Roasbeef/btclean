import BtcLean.Impl.ISA.X86.EvalLegacyLeave

/-!
  # Restoring the x86-64 SignatureHash caller

  A result path must keep the saved output pointer, guard, six
  registers and return link. Its writes may change other local
  variables. The same exit proof therefore applies to both results.

  Checked claims:
  * The checked return restores all six preserved general registers,
    the thread base and direction flag.
  * RAX points at the returned object and RSP skips just the link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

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

variable {i : Nat} {method : UInt8} {offset : Word} {u : State}

/-- The actual checked RET leaves the ABI state expected by the checker. -/
structure Restored (p : Permissions) (s t y : State) : Prop where
  /-- The finite trace from the chosen branch retires a checked return. -/
  path : Returns p t (· = y)
  /-- The return address is the original stack word. -/
  link : y.pc = readLE s.mem (s.regs 4) 8
  /-- The caller sees its original result address in RAX. -/
  result : y.regs 0 = s.regs 7
  /-- The stack pointer skips exactly the return address. -/
  top : y.regs 4 = s.regs 4 + 8
  /-- The six nonvolatile general registers hold their incoming values. -/
  kept : y.regs 3 = s.regs 3 ∧ y.regs 5 = s.regs 5 ∧
    y.regs 12 = s.regs 12 ∧ y.regs 13 = s.regs 13 ∧
    y.regs 14 = s.regs 14 ∧ y.regs 15 = s.regs 15
  /-- Thread-local addressing and direction are unchanged. -/
  thread : y.fsBase = s.fsBase ∧ y.directionFlag = s.directionFlag

/-- The return uses the actual stored address, guard and six saved
registers. No other local contents are needed for this epilogue. -/
theorem AtChoice.finish (h : AtChoice p base sp s i method t offset)
    (code : Mapped base coreAMD64SignatureHash s.mem)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : s.regs 4 = sp + 792) (valid : (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47)
    (read : UserSpan p.readable sp 800) (tls : UserSpan p.readable (s.fsBase + 40) 8)
    (step : CheckedTrace p t u) (site : u.pc = base + 1107)
    (stack : u.regs 4 = sp) (thread : u.fsBase = s.fsBase)
    (guard : readLE u.mem (s.fsBase + 40) 8 = readLE s.mem (s.fsBase + 40) 8)
    (keep : ∀ off : Word, off ∈ [48, 728, 744, 752, 760, 768, 776, 784, 792] →
      readLE u.mem (sp + off) 8 = readLE t.mem (sp + off) 8) :
    ∃ y, Restored p s t y ∧ y.mem = u.mem := by
  have first := h.path.trans step
  have gap : DisjointRead sp 792 (sp + 792) 8 := by
    simpa using (show DisjointRead (sp + 0) 792 (sp + 792) 8 from
      DisjointRead.atOffsets sp (by decide))
  have ret : readLE u.mem (sp + 792) 8 = readLE s.mem (s.regs 4) 8 := by
    rw [keep _ (by decide), h.frame _ _ gap, top]
  have same : readLE u.mem (sp + 728) 8 = readLE u.mem (u.fsBase + 40) 8 := by
    rw [keep _ (by decide), h.slots.2.2.2.2, thread, guard]
  obtain ⟨last, y, endPath, decoded, done, pc, mem, fs, rsp, ax, bx, bp, a, b, c, d, _⟩ :=
    leave (r := u.regs) (f := u.flags) (fs := u.fsBase) (Eval.preserve first code ex) ex
      stack read (by rw [thread]; exact tls) same (by rw [ret]; exact valid)
  rw [← site] at endPath
  have path : CheckedTrace p t last := step.trans endPath
  obtain ⟨bx', bp', a', b', c', d'⟩ := h.saves
  refine ⟨y, ⟨⟨last, y, path, decoded, done, rfl⟩, pc.trans ret,
    ax.trans ((keep 48 (by decide)).trans h.slots.2.2.2.1), ?_,
    ⟨bx.trans ((keep _ (by decide)).trans bx'), bp.trans ((keep _ (by decide)).trans bp'),
      a.trans ((keep _ (by decide)).trans a'), b.trans ((keep _ (by decide)).trans b'),
      c.trans ((keep _ (by decide)).trans c'), d.trans ((keep _ (by decide)).trans d')⟩,
    ⟨fs.trans thread, CheckedTrace.direction ((h.path.trans path).tail done)⟩⟩, mem⟩
  rw [rsp, top, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
