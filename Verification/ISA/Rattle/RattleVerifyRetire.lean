import RattleThreadReturn
import RattleVerifyPops

/-!
  # The protected return from Core VerifyScript

  Core loads its saved guard, subtracts the word at FS + 40
  and branches on the result. The matching words keep the
  processor on the restoring path.

  Checked claims:
  * The mapped guard check and final return agree for twelve cycles.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

set_option maxRecDepth 65536

variable {p : RV64.Permissions} {base fs sp canary ret : Word} {m : Memory}
  {regs r : Nat → Word} {f : Flags}

/-- At the last delete continuation the saved canary selects the
normal epilogue. Twelve cycles restore the original caller, return
the low 32 bits of R12 in RAX and preserve the entire byte memory. -/
theorem verify_retire (mapped : Mapped base Verify.part m)
    (access : UserSpan p.readable sp 2632) (aligned : sp.toNat % 8 = 0)
    (tls : UserSpan p.readable (fs + 40) 8) (tlsAligned : (fs + 40).toNat % 8 = 0)
    (v : readLE m (fs + 40) 8 = canary)
    (stack : r 4 = sp + 2632) (link : Verify.Link p m sp (r 9) ret)
    (saved : Verify.Saved m sp canary r) (bp : regs 5 = sp + 2624)
    (ex : UserSpan p.executable base Verify.part.size) :
    ThreadReturn p ⟨base + 836, regs, f, m, fs⟩ (fun k t =>
      k = 12 ∧ t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
      t.regs 0 = ((regs 12).truncate 32).zeroExtend 64 ∧ t.mem = m) := by
  change readLE m (fs + 40#64) 8 = canary at v
  have copy := saved.2.2.2.2.2.2
  let load := put regs 0 canary
  let diff := put load 0 0
  let cmp : Flags := .compare true canary canary
  refine ThreadReturn.row (off := 836) (n := 4)
    (op := .mov true (.reg 0) (.mem false (some 5) none 0 (-56)))
    (t := ⟨base + 840, load, f, m, fs⟩) mapped ex (by decide +kernel) ?_ ?_ ?_ ?_
  · simpa [Allowed, Operand.permitted, addressOf, bp, BitVec.add_assoc] using
      Spend.xSlot (off := 2568#64) (n := 8) access (by decide)
  · simp [Aligned, AlignedOperand, addressOf, bp, BitVec.add_assoc]
    omega
  · simp [execute, source, write, resize, addressOf, bp, BitVec.add_assoc, copy, load]
  refine ThreadReturn.row (off := 840) (n := 9)
    (op := .sub true (.reg 0) (fsOperand 40))
    (t := ⟨base + 849, diff, cmp, m, fs⟩) mapped ex (by decide +kernel) ?_ ?_ ?_ ?_
  · simpa [Allowed, Operand.permitted, Operand.modify, fsOperand, addressOf] using tls
  · simpa [Aligned, AlignedOperand, fsOperand, addressOf] using tlsAligned
  · simp [execute, fsOperand, source, write, resize, addressOf, v,
      BitVec.add_assoc, load, cmp, diff, put_apply]
  refine ThreadReturn.row (off := 849) (n := 6) (op := .jcc 5 2057)
    (t := ⟨base + 855, diff, cmp, m, fs⟩) mapped ex (by decide +kernel)
    trivial trivial ?_ ?_
  · simp [execute, cmp, Flags.test, Flags.zero, resize, BitVec.add_assoc]
  have keep : diff 5 = sp + 2624 := by
    simp [diff, load, put_apply, bp]
  have kept : diff 12 = regs 12 := by simp [diff, load, put_apply]
  rw [← kept]
  obtain ⟨pc, _, t, path, run, rfl, done⟩ :=
    (verify_pops (fs := fs) (f := cmp) mapped access aligned stack link saved keep ex).thread
  exact ⟨pc, 9, t, path, run, rfl, done⟩

#assert_axioms verify_retire

end BtcLean.Impl.ISA.X86.Rattle
