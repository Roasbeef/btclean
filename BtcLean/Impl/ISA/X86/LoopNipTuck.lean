import BtcLean.Impl.ISA.X86.LoopSites

/-!
  # OP_NIP and OP_TUCK in btcd's x86-64 dispatcher

  Both opcodes call a method of the main stack. The block of OP_NIP takes the
  error out of other registers than the usual ones. The method for OP_TUCK takes
  no number.

  Checked claims:
  * If the method does what the Script rule says, then the dispatcher does so.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

set_option maxRecDepth 100000

/-- The stack in RAX is the only argument. -/
def tuckArgs : Args := fun vm _ _ r => r 0 = vm + 288

variable {j : Job} {lib : Library}

/-- OP_NIP. The method returns its error in RDI and RSI. -/
theorem dispatch_nip (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (run : Leaves j lib 0x79be60 (stackArgs 1) 119 (· 7)) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs 119 := by
  have back : (btcdAMD64DispatchOpcodeBase + word 1288).toNat < 2 ^ 47 := by decide
  refine dispatch_call known (off := 1270) (by decide +kernel) back (fun v s same here image => ?_)
    (fun sp g s runs image => ?_) run
  · have code := (known _ _ here.given.extra).code
    exact arrives_mono (stack_run (by decide +kernel) image code.1 here.run here.link
      (by decide) here.engine (by decide))
      fun t ⟨enters, rax, rbx⟩ => ⟨enters, rax.trans (congrArg (· + 288) here.args.1), rbx⟩
  · obtain ⟨ex, _, image⟩ := image
    obtain ⟨_, r, f, m, fs⟩ := s
    obtain ⟨rfl, stack, thread, low, high⟩ := runs
    dsimp only at stack thread low high ex image
    x86_block image 1294
    exact ⟨(ex.2 1294 (by decide)).1, _, .refl, 1294, 0, by decide +kernel,
      ⟨rfl, stack, thread, low, high⟩, rfl, rfl⟩

/-- OP_TUCK. The method takes no number. -/
theorem dispatch_tuck (known : ∀ I m, j.extra I m → Dispatches j.p I m)
    (run : Handles j lib 0x79c0c0 tuckArgs 125) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs 125 := by
  have back : (btcdAMD64DispatchOpcodeBase + word 1448).toNat < 2 ^ 47 := by decide
  refine dispatch_call known (off := 1435) (by decide +kernel) back (fun v s same here image => ?_)
    (fun sp g s runs _ => ⟨by rw [runs.pc]; exact back, s, .refl, 1448, 0, by decide +kernel,
      runs, rfl, rfl⟩) run
  have code := (known _ _ here.given.extra).code.1
  have link := here.link
  have read := here.engine
  have rax := here.args.1
  obtain ⟨_, r, f, m, fs⟩ := s
  obtain ⟨rfl, stack, thread, low, high⟩ := here.run
  dsimp only at stack thread low high image read rax
  dsimp only at code
  x86_block image
  rw [stack]
  have entry : (0x79c0c0 : Word).toNat < 2 ^ 47 := by decide
  refine ⟨by simpa using read, link, entry, _, .refl, ⟨⟨rfl, rfl, thread, low, high⟩, rfl⟩,
    ?_⟩
  exact congrArg (· + 288) rax

end BtcLean.Impl.ISA.X86.Loop
