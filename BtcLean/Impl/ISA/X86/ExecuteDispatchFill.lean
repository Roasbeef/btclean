import BtcLean.Impl.ISA.X86.ExecuteDispatchBlank

/-!
  # The four active signature slices

  Checked claims:
  * The public key and both DER copies are read from the
    receiver. The final triple comes from the returned registers.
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

/-- The public key, two DER readings and live digest are stored
in the same order as the linked instructions. -/
def dispatchFields (m : Memory) (sp ptr : Word) (r : Nat → Word) : Memory :=
  let m := dispatchSlice m sp 56 (readLE m (ptr + 56) 8) (readLE m (ptr + 64) 8)
    (readLE m (ptr + 72) 8)
  let m := dispatchSlice m sp 80 (readLE m (ptr + 32) 8) (readLE m (ptr + 40) 8)
    (readLE m (ptr + 48) 8)
  let m := dispatchSlice m sp 104 (readLE m (ptr + 32) 8) (readLE m (ptr + 40) 8)
    (readLE m (ptr + 48) 8)
  dispatchSlice m sp 128 (r 0) (r 3) (r 1)

/-- All four triples lie within the local frame. -/
theorem dispatchFields_frame : Framed m (dispatchFields m sp ptr r) sp 152 := by
  unfold dispatchFields dispatchSlice
  iterate 12 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The four measured copies retain the saved receiver, frame,
check pointer, digest and thread registers. -/
theorem dispatchFill
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify s.mem)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 152) (read : UserSpan p.readable sp 176)
    (receiver : UserSpan p.readable ptr 80)
    (pc : s.pc = btcdAMD64BaseSigVerifierVerifyBase + 141)
    (top : s.regs 4 = sp) (arg : readLE s.mem (sp + 168) 8 = ptr) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64BaseSigVerifierVerifyBase + 254 ∧
      t.mem = dispatchFields s.mem sp ptr s.regs ∧ DispatchRegs s.regs t.regs ptr ∧
      t.fsBase = s.fsBase := by
  obtain ⟨_, a, start, next, fs1, key, h1⟩ :=
    dispatchKey (f := s.flags) (fs := s.fsBase) mapped ex read arg receiver write top
  rw [← pc] at start
  have first : CheckedTrace p s a := start
  obtain ⟨_, b, run, site, fs2, der, h2⟩ :=
    dispatchDER (f := a.flags) (fs := a.fsBase) (Eval.preserve first mapped ex)
      ex h1.1 receiver write (h1.2.1.trans top)
  rw [← next] at run
  have second := first.trans run
  obtain ⟨_, c, more, final, fs3, cache, h3⟩ :=
    dispatchCache (f := b.flags) (fs := b.fsBase) (Eval.preserve second mapped ex)
      ex h2.1 receiver write (h2.2.1.trans (h1.2.1.trans top))
  rw [← site] at more
  have third := second.trans more
  obtain ⟨_, t, done, target, fs4, digest, regs⟩ :=
    dispatchDigest (r := c.regs) (f := c.flags) (fs := c.fsBase)
      (Eval.preserve third mapped ex) ex write
      (h3.2.1.trans (h2.2.1.trans (h1.2.1.trans top)))
  rw [← final] at done
  have trans {r a b : Nat → Word} (x : DispatchRegs r a ptr) (y : DispatchRegs a b ptr) :
      DispatchRegs r b ptr := by
    obtain ⟨_, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := x
    obtain ⟨addr, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := y
    exact ⟨addr, q1.trans p1, q2.trans p2, q3.trans p3, q4.trans p4, q5.trans p5,
      q6.trans p6, q7.trans p7, q8.trans p8, q9.trans p9⟩
  have held := trans (trans h1 h2) h3
  refine ⟨t, third.trans done, target, ?_, regs.symm ▸ held,
    fs4.trans (fs3.trans (fs2.trans fs1))⟩
  obtain ⟨_, _, _, _, _, _, _, ax, bx, cx⟩ := held
  rw [digest, cache, der, key, ax, bx, cx]
  rfl

end BtcLean.Impl.ISA.X86.Execute
