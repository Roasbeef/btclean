import BtcLean.Impl.ISA.X86.ExecuteConstructorLocal

/-!
  # The constructor tests the returned interface

  Checked claims:
  * The two checked local copies precede the test. The real error tag
    selects the success or failure clear without changing the caller's slots.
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

variable {s t u v : State}


/-- The nil tag selects the success block. The method could itself be
zero for a successful parse and plays no role in this branch. -/
theorem resultBranch
    (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size) :
    CheckedArrives p ⟨btcdAMD64NewBaseSigVerifierBase + 298, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewBaseSigVerifierBase + (if r 0 = 0 then 361 else 303) ∧
      t.regs = r ∧ t.mem = m ∧ t.fsBase = fs) := by
  x86_block code
  by_cases nil : r 0 = 0
  · rw [ite_eq_left nil, ite_eq_left (by rw [nil]; decide)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right nil, ite_eq_right (by simpa using nil)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The caller selects its return path with a copy of the parser's
entire record still available in its local frame. -/
theorem selectedResult
    (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSigVerifierBase + 143) (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 392) (write : UserSpan p.writable sp 392) :
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64NewBaseSigVerifierBase + (if s.regs 0 = 0 then 361 else 303) ∧
      t.mem = localCopies s.mem sp ∧ t.regs 4 = sp ∧ t.regs 5 = s.regs 5 ∧
      t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧
      t.regs 47 = s.regs 47 ∧ t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 ∧
      t.regs 11 = sp + 168 := by
  obtain ⟨u, path, atTest, mem, stack, frame, tls, seg, l, h, tag, data, ptr⟩ :=
    copyLocals code ex pc top read write
  obtain ⟨_, t, step, next, regs, heap, fs⟩ :=
    resultBranch (r := u.regs) (f := u.flags) (fs := u.fsBase) (Eval.preserve path code ex) ex
  rw [← atTest] at step
  refine ⟨t, path.trans step, ?_⟩
  rw [regs, ← tag, next]
  exact ⟨rfl, heap.trans mem, stack, frame, tls, fs.trans seg, l, h, rfl, data, ptr⟩

end BtcLean.Impl.ISA.X86.Execute
