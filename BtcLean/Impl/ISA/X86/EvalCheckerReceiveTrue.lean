import BtcLean.Impl.ISA.X86.EvalCheckerSelect

/-!
  # Receiving the x86-64 CHECKSIG result allocation

  The call returns into a single move before the common header stores.

  Checked claims:
  * The allocator's return value becomes the destination pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

private def pickupPiece := isa_region coreAMD64EvalScript 13923 3

/-- The allocator return consists of a single register move. -/
def pickupCode := pickupPiece.val

/-- The register move starts immediately after the allocation call. -/
theorem pickup_eq : pickupCode = region coreAMD64EvalScript 13923 3 := pickupPiece.property

/-- Returning from allocation moves the pointer to RCX and
retains the other saved arguments at the rejoin. -/
theorem pickupTrue (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (pc : s.pc = coreAMD64EvalScriptBase + 13923)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size) :
    CheckedArrives p s fun t => t.pc = coreAMD64EvalScriptBase + 13926 ∧ t.mem = s.mem ∧
      t.fsBase = s.fsBase ∧ t.regs 1 = s.regs 0 ∧ t.regs 4 = s.regs 4 ∧
      ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → t.regs i = s.regs i := by
  have code := region_mapped image 13923 3
  have run := region_span ex (by decide +kernel : 13923 + 3 ≤ coreAMD64EvalScript.size)
  rw [← pickup_eq] at code run
  obtain ⟨addr, r, f, m, fs⟩ := s
  dsimp only at code pc ⊢
  rw [show addr = coreAMD64EvalScriptBase + 13923#64 + 0 from pc]
  x86_block code 3
  refine ⟨show (coreAMD64EvalScriptBase + 13926).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [put_apply, ite_eq_right (by omega : i ≠ 1)]

end BtcLean.Impl.ISA.X86.Eval.Checker
