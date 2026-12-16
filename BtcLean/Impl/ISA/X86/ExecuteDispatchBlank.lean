import BtcLean.Impl.ISA.X86.ExecuteDispatchCall

/-!
  # The local ECDSA record

  Checked claims:
  * All seven checked stores clear the same object and retain
    the digest passed back by the signing hash.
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

variable {s : State}

/-- The full check record starts 48 bytes into the caller. -/
def checkBlankMem (m : Memory) (sp : Word) : Memory :=
  checkTailMem (checkHeadMem m sp) sp

/-- The last vector store overlaps the preceding store by one word. -/
theorem checkBlankMem_frame : Framed m (checkBlankMem m sp) sp 152 := by
  unfold checkBlankMem checkTailMem checkHeadMem clearPair
  iterate 14 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The checked zero stores leave the packet pointer in DX. -/
theorem dispatchBlank
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify s.mem)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 152)
    (pc : s.pc = btcdAMD64BaseSigVerifierVerifyBase + 101)
    (top : s.regs 4 = sp) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64BaseSigVerifierVerifyBase + 141 ∧
      t.mem = checkBlankMem s.mem sp ∧ t.regs = put s.regs 2 (sp + 48) ∧ t.fsBase = s.fsBase := by
  obtain ⟨_, u, left, next, first, regs, tls⟩ :=
    checkHead (f := s.flags) (fs := s.fsBase) mapped ex write top lo hi
  rw [← pc] at left
  have path : CheckedTrace p s u := left
  obtain ⟨_, t, right, last, second, keep, seg⟩ :=
    checkTail (f := u.flags) (fs := u.fsBase) (r := u.regs) (Eval.preserve path mapped ex)
      ex write (by rw [regs]; rfl) (by rw [regs]; exact lo) (by rw [regs]; exact hi)
  rw [← next] at right
  rw [first] at second
  exact ⟨t, path.trans right, last, second, keep.trans regs, seg.trans tls⟩

end BtcLean.Impl.ISA.X86.Execute
