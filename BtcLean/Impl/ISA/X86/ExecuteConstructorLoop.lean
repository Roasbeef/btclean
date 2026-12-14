import BtcLean.Impl.ISA.X86.ExecuteConstructorClear

/-!
  # All thirty-six words of the x86-64 verifier result

  Checked claims:
  * Four actual loop iterations and two tail stores clear the
    288-byte output while retaining the branch's interface words.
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

variable {site : Word} {i : Nat}

private def ZeroPoint (s : State) (sp site : Word) (i : Nat) (t : State) : Prop :=
  t.pc = (if i < 4 then site else site + 27) ∧
  ResultRegs s.regs t.regs ∧ t.fsBase = s.fsBase ∧
  t.regs 1 = sp + word (64 * i) ∧ t.regs 2 = word (4 - i) ∧
  t.mem = blankObject s.mem sp (8 * i)

private theorem stepZero (point : ZeroPoint s sp site i t) (below : i < 4)
    (mapped : Mapped site resultCodeBytes s.mem)
    (ex : UserSpan p.executable site resultCodeBytes.size)
    (write : UserSpan p.writable sp 256) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ v, CheckedTrace p t v ∧ ZeroPoint s sp site (i + 1) v := by
  obtain ⟨pc, regs, tls, dst, counter, heap⟩ := point
  have frame : Framed s.mem t.mem sp 256 := by
    rw [heap]
    intro a n gap
    exact blankObject_framed _ _ _ _ _ (fun j hj => le_trans (by omega) (gap j hj))
  rw [ite_eq_left below] at pc
  have fit : 64 * i + 64 ≤ 256 := by omega
  obtain ⟨_, v, trace, next, kept, base, ptr, count, group⟩ :=
    zeroResultGroup (r := t.regs) (f := t.flags) (fs := t.fsBase)
      (frame.mapped (missesText write ex) mapped) ex (write.field (64 * i) 64 fit)
      dst (regs.2.2.2.1.trans lo) (regs.2.2.2.2.1.trans hi) i below counter
  rw [show site + 0 = site from BitVec.add_zero site, ← pc] at trace
  refine ⟨v, trace, next, regs.trans kept, base.trans tls, ?_, count, ?_⟩
  · rw [ptr, Nat.mul_succ, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  rw [group, heap, show 64 * i = 8 * (8 * i) by omega, blankObject_append, Nat.mul_succ]

/-- The common loop and final two stores cover 288 bytes and
retain the caller's error pair. -/
theorem zeroResultLoop (code : Mapped site resultCodeBytes s.mem)
    (exec : UserSpan p.executable site resultCodeBytes.size)
    (resume : (site + 36).toNat < 2 ^ 47)
    (write : UserSpan p.writable sp 288) (pc : s.pc = site)
    (dst : s.regs 1 = sp) (count : s.regs 2 = 4)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ v, CheckedTrace p s v ∧ v.pc = site + 36 ∧ ResultRegs s.regs v.regs ∧
      v.fsBase = s.fsBase ∧ v.mem = blankObject s.mem sp 36 := by
  have head : UserSpan p.writable sp 256 := by simpa using write.field 0 256 (by decide)
  have init : ZeroPoint s sp site 0 s := by
    refine ⟨pc, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      rfl, ?_, count, rfl⟩
    simp [dst, word]
  obtain ⟨t, path, addr, regs, tls, ptr, _, heap⟩ :=
    Core.Copy.run (rel := CheckedStep p) (n := 4) (ZeroPoint s sp site) s init
      (fun _ small _ point => stepZero point small code exec head lo hi)
  have frame : Framed s.mem t.mem sp 256 := by
    rw [heap]
    exact blankObject_framed _ _ 32
  obtain ⟨_, v, step, done, keep, fs, last⟩ :=
    zeroResultEnd (r := t.regs) (f := t.flags) (fs := t.fsBase)
      (frame.mapped (missesText head exec) code) exec resume
      (write.field 256 32 (by decide)) ptr
      (regs.2.2.2.1.trans lo) (regs.2.2.2.2.1.trans hi)
  change t.pc = site + 27 at addr
  rw [← addr] at step
  refine ⟨v, path.trans step, done, keep.symm ▸ regs, fs.trans tls, ?_⟩
  rw [last, heap]
  exact blankObject_append _ _ 32 4

end BtcLean.Impl.ISA.X86.Execute
