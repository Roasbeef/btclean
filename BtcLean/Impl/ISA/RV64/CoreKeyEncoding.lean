import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreLinked
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.X86.EvalConsensusMask

/-!
  # The key encoding rule under consensus flags on RV64

  CheckPubKeyEncoding tests a key only under STRICTENC and
  WITNESS_PUBKEYTYPE. Consensus sets neither.

  Checked claims:
  * The function returns one and changes only its own stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)
open StackBlock (spots)
open X86 (StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g : Nat → Word} {u : State} {sp cell back guard : Word}
  {flags : Script.Flags}

/-- The linked address of CheckPubKeyEncoding. -/
abbrev keyRule : Word := coreRV64CheckPubKeyEncodingBase

/-- The table entry of the stack guard, relative to the function. -/
private theorem keyGuard : coreRV64CheckPubKeyEncodingBase + 7066106#64 = guardSlot := by
  decide

/-- Consensus never sets WITNESS_PUBKEYTYPE. -/
private theorem witnessType (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags >>> 15 &&& 1#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- The function accepts every key. -/
theorem publicKeyRule (linked : Linked p u.mem) (room : Room p 4096 32 0 sp)
    (seen : GuardSeen p u.mem (sp - BitVec.ofNat 64 4096) 4128 cell guard)
    (call : Calling (sp + 32#64) g m keyRule back u) (even : back.toNat % 2 = 0)
    (mask : u.regs 11 = X86.Eval.Consensus.argument flags) :
    ∃ v, CheckedTrace p u v ∧ CallSite (sp + 32#64) g back v ∧ v.regs 10 = 1 ∧
      Changes (spots sp [(8, 8), (24, 8)]) u.mem v.mem := by
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  have ex := (linked .keyEncoding).2
  replace linked := (linked .keyEncoding).1
  simp only [Code.base, Code.image] at linked ex
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  have m2 : X86.Eval.Consensus.argument flags &&& 2#64 = 0#64 :=
    X86.Eval.Consensus.hashType flags
  have m8000 := witnessType flags
  have run : CheckedArrives p ⟨keyRule + 0, r, m0⟩ (fun t => CallSite (sp + 32#64) g back t ∧
      t.regs 10 = 1 ∧ Changes (spots sp [(8, 8), (24, 8)]) m0 t.mem) := by
    rv_steps 6 linked ex room [top, keyGuard, mask, m2, m8000, link, seen.slot, seen.value,
      StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, beq_self_eq_true]
    exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, kept]⟩, rfl, by rv_spots⟩
  exact run

end BtcLean.Impl.ISA.RV64.CoreSpend
