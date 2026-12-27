import BtcLean.Impl.ISA.RV64.LoopSites
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.StackOpcodeImages

/-!
  # OP_VERIFY, OP_NIP and OP_TUCK in btcd's RV64 dispatcher

  These three opcodes call a function with arguments of their own. OP_VERIFY
  passes the opcode record, the engine and an error code. OP_NIP and OP_TUCK
  pass the main stack. nipN returns the removed item in front of its error.

  Checked claim: if the function does what the Script rule says, then the
  dispatcher does so for the opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

set_option maxRecDepth 100000

/-- The arguments of abstractVerify: the opcode record, the engine and the code
of the error. -/
def verifyArgs (code : Word) : Args := fun vm op _ r => r 10 = op ∧ r 11 = vm ∧ r 12 = code

/-- The argument of Tuck: the main stack. -/
def tuckArgs : Args := fun vm _ _ r => r 10 = vm + 288

variable {j : Job} {lib : Library}

/-- The dispatcher meets the rule of OP_VERIFY if abstractVerify does. -/
theorem dispatch_verify (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (run : Runs j lib btcdRV64AbstractVerifyBase (verifyArgs 20) 105) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 105 := by
  refine dispatch_call (off := 858) (back := 868) (err := (· 10)) known
    ⟨by decide +kernel, by decide, fun data r m image ex _ ⟨q, ⟨vm, rec, _⟩, regs⟩ => ?_⟩
    (fun r m image ex read => leave_run (by decide +kernel) image ex read) run
  have vm' : r 10 = j.pl.vm := (regs 10 (by decide)).trans (Eq.trans (by
    rw [settled, show (landing 105).2.lookup 10 = none by decide +kernel]; rfl) vm)
  have rec' : r 11 = record btcdRV64OpcodesBase 105 := (regs 11 (by decide)).trans (Eq.trans (by
    rw [settled, show (landing 105).2.lookup 11 = none by decide +kernel]; rfl) rec)
  have code' : r 12 = 20 := (regs 12 (by decide)).trans (by
    rw [settled, show (landing 105).2.lookup 12 = some 20 by decide +kernel]; rfl)
  refine region_enter (isa_region btcdRV64DispatchOpcode 858 10).property image ex (by decide) rfl
    fun site eq mapped ex => ?_
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ⟨rec', vm', code'⟩, rfl⟩

/-- The dispatcher meets the rule of OP_NIP if nipN does. -/
theorem dispatch_nip (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (run : Leaves j lib btcdRV64NipNBase (stackArgs 1) 119 (· 13)) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 119 := by
  refine dispatch_call (off := 1312) (back := 1326) (err := (· 13)) known
    ⟨by decide +kernel, by decide, fun data r m image ex engine ⟨q, ⟨vm, _⟩, regs⟩ => ?_⟩
    (fun r m image ex read => ?_) run
  · have vm' : r 10 = j.pl.vm := (regs 10 (by decide)).trans (Eq.trans (by
      rw [settled, show (landing 119).2.lookup 10 = none by decide +kernel]; rfl) vm)
    refine region_enter (isa_region btcdRV64DispatchOpcode 1312 14).property image ex (by decide)
      rfl fun site eq mapped ex => ?_
    rv_block mapped
    rw [vm']
    refine ⟨by simpa using byte_access (engine.2 0 (by decide)), ?_⟩
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  · refine region_enter (isa_region btcdRV64DispatchOpcode 1326 14).property image ex (by decide)
      rfl fun site eq mapped ex => ?_
    rv_block mapped
    exact ⟨read, trivial⟩

/-- The block of OP_TUCK calls Tuck. -/
theorem tuck_site : CallBlock j 125 1504 1516 btcdRV64TuckBase tuckArgs := by
  refine ⟨by decide +kernel, by decide, fun data r m image ex engine ⟨q, ⟨vm, _⟩, regs⟩ => ?_⟩
  have vm' : r 10 = j.pl.vm := (regs 10 (by decide)).trans (Eq.trans (by
    rw [settled, show (landing 125).2.lookup 10 = none by decide +kernel]; rfl) vm)
  refine region_enter (isa_region btcdRV64DispatchOpcode 1504 12).property image ex (by decide)
    rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [vm']
  refine ⟨by simpa using byte_access (engine.2 0 (by decide)), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The dispatcher returns after the call of Tuck. -/
theorem tuck_resumes : Resumes 1516 := by decide +kernel

/-- The dispatcher meets the rule of OP_TUCK if Tuck does. -/
theorem dispatch_tuck (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (run : Runs j lib btcdRV64TuckBase tuckArgs 125) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs 125 :=
  dispatch_call (err := (· 10)) known tuck_site
    (fun _ _ image ex read => leave_run tuck_resumes.2 image ex read) run

end BtcLean.Impl.ISA.RV64.Loop
