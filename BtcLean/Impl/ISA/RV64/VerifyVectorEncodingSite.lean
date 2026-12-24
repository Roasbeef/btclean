import BtcLean.Impl.ISA.RV64.VerifyVectorSignaturePush
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodingSite

/-!
  # Deleting the signature beside any key vector

  Consensus clears the constant-script-code policy bit. The deletion
  count then has no effect, even if the signature matches the hash push.

  Checked claims:
  * Every returned builder leads through the deletion scan and cleanup to
    the first encoding call with the original vectors and flag word.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {ptr address array data : Word} {hash signature key : List UInt8}
  {s t b out : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The builder's return determines the script code at the signature
encoding test, for a null or an allocated key. -/
theorem BuiltPush.encodingSite {ctx : LoopFrame}
    (built : BuiltPush hash signature key ptr address array data s t b out ctx)
    (clear : (ctx.flags >>> 16) &&& 1 = 0)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ u, AtEncoding hash signature key ptr address array s t u ctx := by
  obtain ⟨a, invoked⟩ := built.invoke (keyHashSmall size)
  have input := built.inputs invoked bound
  obtain ⟨loop, path, frame, init⟩ := invoked.begin input size
  obtain ⟨test, run, same, pc, regs, view⟩ := init.first size
  have scan : DeleteScan hash signature [] data 0 0 198 a test :=
    ⟨(DeleteSteps.checked path).trans run, deleteFrames frame same, pc, regs, view, by simp⟩
  obtain ⟨endTest, result⟩ := scan.complete size bound
  obtain ⟨ready, stage⟩ := result.ready size bound
  obtain ⟨back, del⟩ := stage.returned invoked size input.guard
  obtain ⟨u, clean⟩ := del.cleanupWith invoked clear input.size size bound
  have memory : CodeMemory hash signature key ptr address array t.regs u.mem := by
    rw [clean.mem]
    exact del.codeMemory built invoked size bound
  exact ⟨u, ⟨data, b, out, a, back, built, invoked, del, clean⟩, clean.pc, clean.live,
    memory, memory.image.checker size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
