import BtcLean.Impl.ISA.X86.ExecuteConstructorEmpty

/-!
  # Tag and publication of the x86-64 base verifier

  Checked claims:
  * On the successful branch the linked code writes one byte and
    copies fourteen fields from the lower record into the caller.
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

variable {s t : State}

/-- The successful branch writes tag one and computes the output
record pointer immediately following its eight-byte header. -/
theorem setKind
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (top : r 4 = sp) (write : UserSpan p.writable sp 696) :
    CheckedArrives p ⟨btcdAMD64NewBaseSigVerifierBase + 410, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewBaseSigVerifierBase + 426 ∧
      t.mem = storeLE 1 m (sp + 408) 1 ∧ t.fsBase = fs ∧ ResultRegs r t.regs ∧
      t.regs 1 = sp + 416) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have active := mapped.afterStore 1 1 (safe.storeField 408 1 (by decide))
  x86_block active 426
  simp only [top, zeroAdd]
  exact ⟨(ex.2 426 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The checked publication uses the previous local copy as its
source and leaves every output word available to the caller. -/
theorem publishRecord
    (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSigVerifierBase + 410)
    (top : s.regs 4 = sp) (ptr : s.regs 11 = sp + 168)
    (read : UserSpan p.readable sp 696) (write : UserSpan p.writable sp 696) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64NewBaseSigVerifierBase + 494 ∧
      t.mem = copyFields (storeLE 1 s.mem (sp + 408) 1) (sp + 168) (sp + 416) 14 ∧
      t.fsBase = s.fsBase ∧ ResultRegs s.regs t.regs := by
  obtain ⟨_, u, tag, next, mem, fs, regs, dst⟩ :=
    setKind (fs := s.fsBase) (f := s.flags) code ex top write
  rw [← pc] at tag
  have src := regs.2.2.2.2.2.1.trans ptr
  obtain ⟨_, t, run, done, heap, stack, frame, g, seg, l, h, ax, bx, _, last⟩ :=
    (copySites (r := u.regs) (f := u.flags) (fs := u.fsBase) (Eval.preserve tag code ex)
      ex (.atOffsets sp (by decide)) (read.field 168 112 (by decide))
      (write.field 416 112 (by decide))).2.2 src dst
  rw [← next] at run
  rw [mem] at heap
  exact ⟨t, tag.trans run, done, heap, seg.trans fs,
    regs.trans ⟨stack, frame, g, l, h, last, ax, bx⟩⟩

end BtcLean.Impl.ISA.X86.Execute
