import BtcLean.Impl.ISA.X86.EvalEqualSize

/-!
  # The x86-64 Boolean request and its one-instruction return

  Empty and nonempty Boolean values rejoin at +17955. Only the
  nonempty arm needs the return instruction that moves RAX to RCX.

  Checked claims:
  * The checked clear and size calculation use the mapped script body.
  * The return site moves the fresh pointer without changing memory.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

private def resumePiece := isa_region coreAMD64EvalScript 17952 3

/-- The allocator return consists of a single register move. -/
def resumeCode := resumePiece.val

/-- The register move starts immediately after the allocation call. -/
theorem resume_eq : resumeCode = region coreAMD64EvalScript 17952 3 := resumePiece.property

/-- A mapped interpreter supplies the exact hot and cold pieces
for the Boolean request from the selected vector. -/
theorem requestSlot (yes : Bool) (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 17910)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size)
    (len : readLE s.mem (s.regs 14 + 8) 8 - readLE s.mem (s.regs 14) 8 = if yes then 1 else 0)
    (read : UserSpan p.readable (s.regs 14) 24) (dest : UserSpan p.writable (s.regs 3) 24)
    (save : UserSpan p.writable (s.regs 4 - 8) 8) :
    CheckedArrives p s (SlotRequest s.mem s.regs s.fsBase (s.regs 3) yes) := by
  have hot := region_mapped image 17910 42
  have cold := region_mapped image 18129 7
  have run := region_span ex (by decide +kernel : 17910 + 42 ≤ coreAMD64EvalScript.size)
  have arm := region_span ex (by decide +kernel : 18129 + 7 ≤ coreAMD64EvalScript.size)
  rw [← size_eq.1] at hot run
  rw [← size_eq.2] at cold arm
  have path := sizeSlot (f := s.flags) (fs := s.fsBase) yes hot cold rfl run arm len read dest save
  rw [show coreAMD64EvalScriptBase + 17910#64 + 0 = s.pc from pc.symm] at path
  exact path

/-- Returning from allocation moves the pointer to RCX and
retains the other saved arguments at the rejoin. -/
theorem pickup (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 17952)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size) :
    CheckedArrives p s fun t => t.pc = coreAMD64EvalScriptBase + 17955 ∧ t.mem = s.mem ∧
      t.fsBase = s.fsBase ∧ t.regs 1 = s.regs 0 ∧ t.regs 4 = s.regs 4 ∧
      ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → t.regs i = s.regs i := by
  have code := region_mapped image 17952 3
  have run := region_span ex (by decide +kernel : 17952 + 3 ≤ coreAMD64EvalScript.size)
  rw [← resume_eq] at code run
  obtain ⟨addr, r, f, m, fs⟩ := s
  dsimp only at code pc ⊢
  rw [show addr = coreAMD64EvalScriptBase + 17952#64 + 0 from pc]
  x86_block code 3
  refine ⟨show (coreAMD64EvalScriptBase + 17955).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [put_apply, ite_eq_right (by omega : i ≠ 1)]

end BtcLean.Impl.ISA.X86.Eval.Equal
