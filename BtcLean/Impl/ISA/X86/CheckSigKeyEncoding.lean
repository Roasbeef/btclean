import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.X86.HeapCall

/-!
  # The key encoding rule for any operand on x86-64

  Both rules about key encodings are policy. Consensus never sets their
  flags, so the function reads neither the key nor the version.

  Checked claims:
  * The function returns one and changes only its own stack.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g : Nat → Word} {u : State} {sp fs back : Word}
  {flags : Script.Flags}

/-- The linked address of CheckPubKeyEncoding. -/
abbrev keyRule : Word := coreAMD64CheckPubKeyEncodingBase

/-- The function accepts every key. -/
theorem publicKeyRule (linked : Linked p u.mem) (room : StackRoom p 4112 32 0 sp)
    (call : Calling (sp + 32#64) fs g m keyRule back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4144 (fs + 40#64) 8)
    (mask : u.regs 6 = Eval.Consensus.argument flags) :
    ∃ v, CheckedTrace p u v ∧ CallSite (sp + 32#64) fs g back v ∧ v.regs 0 = 1 ∧
      Changes (spots sp [(8, 8)]) u.mem v.mem := by
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 32#64 - 8 = sp + 24#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  have ex := (linked .keyEncoding).2
  replace linked := (linked .keyEncoding).1
  simp only [Code.base, Code.image] at linked ex
  have m2 : (Eval.Consensus.argument flags).truncate 8 &&& 2#8 = 0#8 :=
    (Eval.Consensus.masks flags).2.2.2.1
  have m8000 : Eval.Consensus.argument flags &&& 32768#64 = 0#64 :=
    (Eval.Consensus.masks flags).2.2.1
  have run : CheckedArrives p ⟨keyRule + 0, r, f, m0, fs0⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 32#64 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.fsBase = fs0 ∧
      t.regs 0 = 1 ∧ Changes (spots sp [(8, 8)]) m0 t.mem) := by
    x86_steps 4 linked ex room [top, mask, m2, m8000, Eval.Consensus.move flags, link,
      StackReads.foreign away, StackReads.foreignTop away, Bool.false_eq_true,
      ↓reduceIte, BitVec.reduceSignExtend, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.reduceSetWidth, beq_self_eq_true, Bool.not_true]
    x86_block linked
    x86_norm [top, link]
    exact ⟨by stack_access room, user, trivial, trivial, by simp [calleeSaved], by spot_changes⟩
  obtain ⟨-, v, path, pc, rsp, same, seg, bit, keep⟩ := run
  exact ⟨v, path, ⟨pc, rsp, fun j mem => (same j mem).trans (kept j mem), seg,
    path.direction.trans df⟩, bit, keep⟩

end BtcLean.Impl.ISA.X86.CheckSig
