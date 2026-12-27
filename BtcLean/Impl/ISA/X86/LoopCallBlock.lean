import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.LoopSpot

/-!
  # A dispatcher block that calls one function on x86-64

  Most opcodes of btcd have a function of their own. The block of such an opcode
  loads the arguments, calls the function and returns its error. This module
  states the two parts of the block, so that the proofs for a stack with too
  many items can use them, too.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The block of the opcode `op` starts at `off`. It calls `fn` with the arguments `args`, and the
call returns to `back`. The registers at the return hold the error `err`. -/
structure CallBlock (j : Job) (op : UInt8) (off back : Nat) (fn : Word) (args : Args)
    (err : (Nat → Word) → Word) : Prop where
  /-- The jump table leads to the block. -/
  leaf : leaf op = off
  /-- The return address is canonical. -/
  link : (btcdAMD64DispatchOpcodeBase + word back).toNat < 2 ^ 47
  /-- The block loads the arguments and calls the function. -/
  go : ∀ (v : Visit) (s : State), v.op = op → AtSpot (j.under 8) v off s →
    Linked j.p (fun _ => True) s.mem (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode) →
    CheckedArrives j.p s fun t =>
      Enters fn (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g s.mem t ∧
        args j.pl.vm (record btcdAMD64OpcodesBase op) v.data t.regs
  /-- After the call the dispatcher returns the error. -/
  leave : ∀ (sp g : Word) (s : State), Runs (btcdAMD64DispatchOpcodeBase + word back) sp g s →
    Linked j.p (fun _ => True) s.mem (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode) →
    CheckedArrives j.p s fun t => ∃ last n, Resumes last n ∧
      Runs (btcdAMD64DispatchOpcodeBase + word last) sp g t ∧ t.regs 0 = err s.regs ∧
      t.mem = s.mem

/-- The code of the dispatcher without the claim about the inputs. -/
theorem Dispatches.free {p : RV64.Permissions} {I : Word → Prop}
    {m : BtcLean.Impl.Btcd.RiscV.Memory} (h : Dispatches p I m) :
    Linked p (fun _ => True) m (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode) :=
  ⟨h.code.1, h.code.2.1.mono fun _ _ => trivial, h.code.2.2⟩

end BtcLean.Impl.ISA.X86.Loop
