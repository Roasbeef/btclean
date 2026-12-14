import BtcLean.Impl.ISA.X86.ExecuteBaseParser

/-!
  # Both x86-64 signature parser work areas

  Checked claims:
  * The constructor clears only its 288-byte result and 112-byte temporary.
  * The parser clears its own 112-byte result at the caller's stack pointer.
  * Both clears retain every argument and saved frame pointer.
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

variable {s t : State} {site : Word}

/-- Both LEA instructions select a 112-byte record followed by the
same store sequence. The linked code preserves both argument slices. -/
theorem clearParserAt {code : Array (BitVec 8)} {base : Word} {off : Nat}
    (mapped : Mapped base code s.mem) (ex : UserSpan p.executable base code.size)
    (eq : recordCode = ISA.region code off 34) (fit : off + 34 < code.size)
    (write : UserSpan p.writable sp 112)
    (pc : s.pc = base + word off) (dst : s.regs 2 = sp)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + word (off + 34) ∧ t.regs = s.regs ∧
      t.fsBase = s.fsBase ∧ Framed s.mem t.mem sp 112 := by
  have stores : Mapped (base + word off) recordCode s.mem := by
    rw [eq]
    exact region_mapped mapped off 34
  have run : UserSpan p.executable (base + word off) recordCode.size := by
    rw [eq, region_size fit.le]
    exact ex.field off 34 fit.le
  have endPc : base + word off + 34 = base + word (off + 34) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have next := (ex.2 _ fit).1
  rw [← endPc] at next
  obtain ⟨_, v, path, done, regs, tls, frame⟩ := clearRecord (r := s.regs)
    (f := s.flags) (fs := s.fsBase) stores run next write dst lo hi
  rw [show base + word off + 0 = base + word off from BitVec.add_zero _, ← pc] at path
  exact ⟨v, path, done.trans endPc, regs, tls, frame⟩

/-- From the first clear loop up to the parser call, the constructor
writes only its two work areas. The saved BP between them is untouched. -/
theorem prepareBase
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (write : UserSpan p.writable sp 808) (pc : s.pc = btcdAMD64NewBaseSigVerifierBase + 59)
    (top : s.regs 4 = sp + 80) (dst : s.regs 2 = sp + 488) (count : s.regs 10 = 4)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64NewBaseSigVerifierBase + 138 ∧
      VerifierRegs s.regs t.regs ∧ t.fsBase = s.fsBase ∧
      ∃ heap, Framed s.mem heap (sp + 488) 288 ∧ Framed heap t.mem (sp + 360) 112 := by
  have image := region_mapped mapped 59 37
  rw [← baseLoop_eq] at image
  have run : UserSpan p.executable (btcdAMD64NewBaseSigVerifierBase + 59) verifierCode.size :=
    ex.field 59 37 (by decide +kernel)
  obtain ⟨u, path, done, saved, tls, frame⟩ := clearVerifierLoop image run (by decide)
    (write.field 488 288 (by decide)) pc dst count lo hi
  obtain ⟨_, v, mid, next, ptr, regs, seg, same⟩ :=
    selectBaseRecord (r := u.regs) (f := u.flags) (fs := u.fsBase)
      (Eval.preserve path mapped ex) ex (saved.1.1.trans top)
  change u.pc = btcdAMD64NewBaseSigVerifierBase + 96 at done
  rw [← done] at mid
  have both := saved.trans regs
  obtain ⟨t, rest, after, keep, fs, area⟩ :=
    clearParserAt (Eval.preserve (path.trans mid) mapped ex) ex recordCode_eq.1
      (by decide +kernel) (write.field 360 112 (by decide)) next ptr
      (both.1.2.2.2.1.trans lo) (both.1.2.2.2.2.1.trans hi)
  refine ⟨t, (path.trans mid).trans rest, after, keep.symm ▸ both, fs.trans (seg.trans tls),
    _, frame, ?_⟩
  rwa [same] at area

end BtcLean.Impl.ISA.X86.Execute
