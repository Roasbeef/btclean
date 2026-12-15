import BtcLean.Impl.ISA.X86.ExecuteObjectLoop

/-!
  # Both x86-64 CHECKSIG object copy sites

  Checked claims:
  * The linked sites compute both pairs of disjoint locations.
  * Each site copies the full object, preserving the error pair.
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

variable {s t u : State}

/-- The first site addresses the constructor result and the upper
temporary. The second addresses that temporary and the lower verifier. -/
theorem pointObject (second : Bool)
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig m)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (top : r 4 = sp) :
    CheckedArrives p
      ⟨btcdAMD64OpcodeCheckSigBase + (if second then 2096 else 2010), r, f, m, fs⟩
      (fun t =>
        t.pc = btcdAMD64OpcodeCheckSigBase + (if second then 2118 else 2027) ∧
        t.mem = m ∧ t.fsBase = fs ∧ ObjectRegs r t.regs ∧
        t.regs 10 = sp + word (if second then 728 else 0) ∧
        t.regs 2 = sp + word (if second then 424 else 728) ∧ t.regs 11 = 4) := by
  cases second <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · x86_block mapped 2027
    simp only [top, zeroAdd]
    exact ⟨(ex.2 2027 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  x86_block mapped 2118
  simp only [top, zeroAdd]
  exact ⟨(ex.2 2118 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Each site runs its own checked setup and transfers 36 doublewords
from the actual source to the measured disjoint destination. -/
theorem moveObject (second : Bool)
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (pc : s.pc = btcdAMD64OpcodeCheckSigBase + (if second then 2096 else 2010))
    (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 1016) (write : UserSpan p.writable sp 1016) :
    ∃ t, CheckedTrace p s t ∧
      t.pc = btcdAMD64OpcodeCheckSigBase + (if second then 2187 else 2096) ∧
      t.mem = copyFields s.mem (sp + word (if second then 728 else 0))
        (sp + word (if second then 424 else 728)) 36 ∧
      t.fsBase = s.fsBase ∧ ObjectRegs s.regs t.regs := by
  obtain ⟨_, u, run, point, mem, seg, regs, src, dst, len⟩ :=
    pointObject (f := s.flags) (fs := s.fsBase) second mapped ex top
  rw [← pc] at run
  let site := btcdAMD64OpcodeCheckSigBase + (if second then 2118 else 2027)
  have parts : Mapped site objectCode u.mem ∧
      UserSpan p.executable site objectCode.size ∧ (site + 69).toNat < 2 ^ 47 := by
    rw [mem]
    unfold site
    cases second
    · rw [objectCode_eq.1]
      exact ⟨region_mapped mapped _ _, ex.field 2027 69 (by decide +kernel), by decide⟩
    rw [objectCode_eq.2]
    exact ⟨region_mapped mapped _ _, ex.field 2118 69 (by decide +kernel), by decide⟩
  obtain ⟨t, step, addr, keep, tls, heap⟩ := objectLoop
    parts.1 parts.2.1 parts.2.2
    (read.field (if second then 728 else 0) 288 (by cases second <;> decide))
    (write.field (if second then 424 else 728) 288 (by cases second <;> decide))
    (.atOffsets sp (by cases second <;> decide)) point src dst len
  refine ⟨t, run.trans step, ?_, ?_, tls.trans seg, regs.trans keep⟩
  · rw [addr]
    cases second <;> rfl
  rw [heap, mem]

end BtcLean.Impl.ISA.X86.Execute
