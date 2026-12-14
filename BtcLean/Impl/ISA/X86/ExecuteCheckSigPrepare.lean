import BtcLean.Impl.ISA.X86.ExecuteCheckSigBase
import BtcLean.Impl.ISA.X86.EvalLoop

/-!
  # Preparing the x86-64 base verifier objects

  Checked claims:
  * The actual second witness-program test leads to the second clear.
  * Both loops together preserve the caller registers and bound all stores.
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

/-- After selecting the first clear, both checked loops preserve the
signature and the stack and confine writes to the two new objects. -/
theorem prepareObjects (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 1400) (access : UserSpan p.readable vm 440)
    (pc : s.pc = btcdAMD64OpcodeCheckSigBase + 475) (top : s.regs 4 = sp + 296)
    (engine : s.regs 9 = vm) (dst : s.regs 2 = sp + 720) (count : s.regs 10 = 4)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (away : DisjointRead sp 1400 vm 440) (program : readLE s.mem (vm + 392) 8 = 0) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64OpcodeCheckSigBase + 1972 ∧
      SignatureRegs s.regs t.regs ∧ t.fsBase = s.fsBase ∧
      Framed s.mem t.mem (sp + 720) 592 := by
  obtain ⟨u, path, done, saved, tls, frame⟩ :=
    clearObject mapped ex (.inl rfl) (write.field 720 288 (by decide)) pc dst count lo hi
  have gap : DisjointRead (sp + 720) 288 (vm + 392) 8 :=
    (away.storeField 720 288 (by decide)).field 392 8 (by decide)
  obtain ⟨_, v, mid, next, regs, base, start, size, same⟩ :=
    nextVerifier (r := u.regs) (f := u.flags) (fs := u.fsBase) (Eval.preserve path mapped ex)
      ex (saved.1.trans top) (saved.2.2.2.2.2.1.trans engine) access
      ((frame _ _ gap).trans program)
  change u.pc = btcdAMD64OpcodeCheckSigBase + 512 at done
  rw [← done] at mid
  have both := saved.trans regs
  obtain ⟨t, last, after, keep, seg, fields⟩ :=
    clearObject (Eval.preserve (path.trans mid) mapped ex) ex (.inr rfl)
      (write.field 1024 288 (by decide)) next start size
      (both.2.2.2.1.trans lo) (both.2.2.2.2.1.trans hi)
  refine ⟨t, (path.trans mid).trans last, after, both.trans keep, seg.trans (base.trans tls), ?_⟩
  intro a n safe
  have second : DisjointRead (sp + 1024) 288 a n := by
    simpa [BitVec.add_assoc] using safe.storeField 304 288 (by decide)
  rw [fields _ _ second, same]
  exact frame _ _ (by simpa using safe.storeField 0 288 (by decide))

end BtcLean.Impl.ISA.X86.Execute
