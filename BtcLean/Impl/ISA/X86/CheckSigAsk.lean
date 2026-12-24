import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.CheckSigBody
import BtcLean.Impl.ISA.X86.CallTable

/-!
  # The virtual checker call of x86-64 EvalChecksig

  The helper passes the signature, the key, its script object and the
  signature version to the first method of the checker. It stores the
  returned byte for the interpreter.

  Checked claims:
  * The call target is the first entry of the method table.
  * The helper returns one after either answer, because the policy rule for
    null signatures is never active.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs sig key version checker table target out : Word} {flags : Script.Flags}

/-- The arguments of the checker call. -/
theorem askChecker (linked : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (object : readLE m sp 8 = checker) (first : readLE m checker 8 = table)
    (entry : readLE m table 8 = target) (read : UserSpan p.readable checker 8)
    (read2 : UserSpan p.readable table 8) (user : target.toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 693, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m target (here + 716) t ∧ t.regs 7 = checker ∧ t.regs 6 = r 5 ∧
      t.regs 2 = r 12 ∧ t.regs 1 = sp + 48#64 ∧
      t.regs 8 = ((r 3).truncate 32).zeroExtend 64) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_walk linked ex room [top, object, first, entry]
  refine ⟨⟨read2, by stack_access room⟩, user, _, .refl,
    ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply]

/-- The answer is stored. The helper itself succeeds. -/
theorem takeAnswer (linked : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (mask : r 13 = Eval.Consensus.argument flags) (place : r 15 = out)
    (write : UserSpan p.writable out 1) (gap : DisjointRead out 1 (sp + 8#64) 1)
    (spill : m (sp + 8#64) = 1) {ok : Bool}
    (bit : (r 0).truncate 8 = if ok then (1 : BitVec 8) else 0) :
    CheckedArrives p ⟨here + 716, r, f, m, fs⟩ (fun t => t.pc = here + 594 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧
      t.mem = storeLE 1 m out (r 0) ∧ (t.regs 0).truncate 8 = (1 : BitVec 8)) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 1 linked ex room [top, place]
  x86_block linked 594
  rw [bit]
  cases ok
  · simp (config := { decide := true }) only [↓reduceIte]
    have spill2 : storeLE 1 m out (r 0) (sp + 8#64) = 1 := by
      have := (storeLE_changes (n := 1) (m := m) (v := r 0) (a := out)).read
        (.single gap)
      rw [readByte, readByte, spill] at this
      simpa using congrArg (BitVec.truncate 8) this
    have policy : Eval.Consensus.argument flags &&& 16384#64 = 0#64 :=
      (Eval.Consensus.masks flags).2.1
    x86_steps 1 linked ex room [top, mask, policy, readByte, spill2] 594
    simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simpa [put_apply] using top, rfl, rfl⟩
  · simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, bit⟩

end BtcLean.Impl.ISA.X86.CheckSig
