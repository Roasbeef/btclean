import BtcLean.Impl.ISA.X86.ExecuteObjectMove
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # The copies of the verifier for a witness program on x86-64

  The CHECKSIG opcode copies the result of the constructor twice. The code for a
  version-zero witness program is the same as the code for a legacy script, at
  other addresses.

  Checked claims:
  * Both copies run and keep the error of the constructor.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp : Word} {s : State}

/-- One of the two copies. -/
private theorem segwitMove (second : Bool)
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (pc : s.pc = btcdAMD64OpcodeCheckSigBase + (if second then 1631 else 1545))
    (top : s.regs 4 = sp) (read : UserSpan p.readable sp 1016)
    (write : UserSpan p.writable sp 1016) :
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64OpcodeCheckSigBase + (if second then 1722 else 1631) ∧
      t.mem = copyFields s.mem (sp + word (if second then 728 else 0))
        (sp + word (if second then 424 else 728)) 36 ∧
      t.fsBase = s.fsBase ∧ ObjectRegs s.regs t.regs := by
  let site := btcdAMD64OpcodeCheckSigBase + (if second then 1653 else 1562)
  have point : CheckedArrives p s fun t => t.pc = site ∧ t.mem = s.mem ∧ t.fsBase = s.fsBase ∧
      ObjectRegs s.regs t.regs ∧ t.regs 10 = sp + word (if second then 728 else 0) ∧
      t.regs 2 = sp + word (if second then 424 else 728) ∧ t.regs 11 = 4 := by
    unfold site
    refine from_pc pc ?_
    cases second <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · x86_block mapped 1562
      simp only [top, zero_add_word]
      exact ⟨(ex.2 1562 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    x86_block mapped 1653
    simp only [top, zero_add_word]
    exact ⟨(ex.2 1653 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨_, u, run, at_, mem, seg, regs, src, dst, len⟩ := point
  have parts : Mapped site objectCode u.mem ∧ UserSpan p.executable site objectCode.size ∧
      (site + 69).toNat < 2 ^ 47 := by
    rw [mem]
    unfold site
    cases second
    · rw [show objectCode = ISA.region btcdAMD64OpcodeCheckSig 1562 69 from
        objectCode_eq.1.trans (by decide +kernel)]
      exact ⟨region_mapped mapped _ _, ex.field 1562 69 (by decide +kernel), by decide⟩
    rw [show objectCode = ISA.region btcdAMD64OpcodeCheckSig 1653 69 from
      objectCode_eq.1.trans (by decide +kernel)]
    exact ⟨region_mapped mapped _ _, ex.field 1653 69 (by decide +kernel), by decide⟩
  obtain ⟨t, step, addr, keep, tls, heap⟩ := objectLoop
    parts.1 parts.2.1 parts.2.2
    (read.field (if second then 728 else 0) 288 (by cases second <;> decide))
    (write.field (if second then 424 else 728) 288 (by cases second <;> decide))
    (.atOffsets sp (by cases second <;> decide)) at_ src dst len
  refine ⟨t, run.trans step, ?_, by rw [heap, mem], tls.trans seg, regs.trans keep⟩
  rw [addr]
  cases second <;> rfl

/-- The opcode reaches the test of the error after both copies. -/
theorem segwitCopied
    (code : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (pc : s.pc = btcdAMD64OpcodeCheckSigBase + 1545) (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 1016) (write : UserSpan p.writable sp 1016) :
    CheckedArrives p s fun t => t.pc = btcdAMD64OpcodeCheckSigBase + 1722 ∧
      t.mem = verifierMoves s.mem sp ∧ ObjectRegs s.regs t.regs := by
  obtain ⟨u, path, next, mem, _, keep⟩ := segwitMove false code ex pc top read write
  obtain ⟨t, path', done, heap, _, regs⟩ :=
    segwitMove true (Eval.preserve path code ex) ex next (keep.1.trans top) read write
  refine ⟨by rw [pc]; decide, t, path.trans path', done, ?_, keep.trans regs⟩
  change u.mem = copyFields s.mem (sp + 0) (sp + 728) 36 at mem
  rw [show sp + 0 = sp from BitVec.add_zero sp] at mem
  rw [mem] at heap
  exact heap

end BtcLean.Impl.ISA.X86.Execute
