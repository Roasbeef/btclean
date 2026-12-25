import BtcLean.Impl.ISA.X86.AbstractLoop
import BtcLean.Impl.ISA.X86.LoopSites

/-!
  # OP_VERIFY in btcd's x86-64 dispatcher

  The block of OP_VERIFY calls abstractVerify, which OP_EQUALVERIFY and other
  opcodes use too. It also passes the code of the error.

  Checked claim: if abstractVerify does what the Script rule says, then the
  dispatcher does so for OP_VERIFY.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library}

/-- The dispatcher runs OP_VERIFY. -/
theorem dispatch_verify (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (run : Handles j lib btcdAMD64AbstractVerifyBase (verifyArgs 20) 105) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs 105 := by
  have back : (btcdAMD64DispatchOpcodeBase + word 885).toNat < 2 ^ 47 := by decide
  refine dispatch_call known (off := 866) (by decide +kernel) back (fun v s same here image => ?_)
    (fun sp g s runs _ => ⟨by rw [runs.pc]; exact back, s, .refl, 885, 0, by decide +kernel,
      runs, rfl, rfl⟩) run
  have code := (known _ _ here.given.extra).code.1
  have link := here.link
  have args := here.args
  rw [same] at args
  obtain ⟨_, r, f, m, fs⟩ := s
  obtain ⟨rfl, stack, thread, low, high⟩ := here.run
  dsimp only at stack thread low high image args
  dsimp only at code
  x86_block image
  rw [stack]
  have entry : btcdAMD64AbstractVerifyBase.toNat < 2 ^ 47 := by decide
  exact ⟨link, entry, _, .refl, ⟨⟨rfl, rfl, thread, low, high⟩, rfl⟩, args.2.1, args.1, rfl⟩

end BtcLean.Impl.ISA.X86.Loop
