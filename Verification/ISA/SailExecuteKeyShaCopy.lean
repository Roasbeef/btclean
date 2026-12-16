import SailOneImage
import SailExecuteKeyShaSpend

/-!
  # The live SHA-256 result copied into the RIPEMD-160 caller

  Resume from the existing SHA-256 service response. The wrapper
  copies all 32 digest bytes into its local slice and transfers
  control to the linked RIPEMD-160 wrapper.

  Checked claims:
  * For every permitted SHA-256 return the copied bytes are the
    SHA-256 of the actual key.
  * The checked copy and call retire in Sail with ordinary RAM.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior permissions)
open PushFixture (ram ordinary below)
open EngineWitness (separate)
open EngineWitness.KeyHash (AfterSha RipemdCall)

set_option maxRecDepth 65536

variable {m : Memory} {sig : List UInt8} {signature key : Script.Token} {t u : State}
  {back : State}

/-- Fetches limited to one certified text interval are also
admissible under the original btcd permissions. -/
theorem textAllowed (base : Word) (n : Nat) :
    (withinText ram base n).Within permissions :=
  ⟨(textWithin ram base n).1, within.2⟩

/-- The next checked segment stays inside the linked Hash160
wrapper until the call to the RIPEMD-160 wrapper. -/
abbrev hashText : Permissions := withinText ram btcdRV64Hash160Base btcdRV64Hash160.size

/-- The checked copy, paired copy and actual caller slice all have
the same source and destination states. -/
structure Copied (key : Script.Token) (u back t : State) : Prop where
  /-- The linked call keeps every byte of the prior SHA output. -/
  call : RipemdCall key u back t
  /-- The wrapper supplies every instruction byte of this segment. -/
  narrow : CheckedTrace hashText back t
  /-- Sail agrees at every step from the SHA continuation. -/
  sail : Relation.ReflTransGen
    (PairedIn ram (singleImageFamily btcdRV64Hash160Base btcdRV64Hash160)) back t

/-- The checked wrapper copies all 32 bytes of every admitted SHA
result, then calls the pinned RIPEMD-160 wrapper with that copy. -/
theorem copySha (after : AfterSha m sig signature key u back) :
    ∃ t, Copied key u back t := by
  obtain ⟨answer, data, spill, result, _⟩ := after
  have image := data.caller
  obtain ⟨t, path, pc, link, stack, g, ptr, len, cap, effect, copy⟩ :=
    Execute.invokeRipemd (p := hashText) (r := back.regs) image.1 (restricted image.2.1)
      (by
        rw [answer.stack]
        exact EngineWitness.outside (by decide) (by decide) image.2.2.1 image.2.2.2)
      (by rw [answer.stack]; exact below (by decide))
      (by rw [answer.stack]; exact EngineWitness.writable (by decide) (by decide))
  rw [← answer.pc] at path
  rw [answer.stack] at effect
  have sail := oneSegment hashFetches ordinary image.2.1 image.1 path (by rw [pc]; decide)
  refine ⟨t, ⟨path.mono (textAllowed _ _), pc, link, stack.trans answer.stack,
    g.trans answer.thread, ?_, len, cap, effect, ?_, ?_, ?_, ?_, ?_⟩, path, sail⟩
  · rw [stack, ptr]
  · rw [ptr, answer.stack]
    exact EngineWitness.readable (by decide)
  · intro j hj
    rw [ptr]
    exact (copy j (hj.trans_le (Sha256.sha256_length key.data).le)).trans (answer.digest j hj)
  · rw [stack]
    apply Eq.trans _ answer.outer
    apply effect
    rw [answer.stack]
    exact separate (by decide) (by decide) (by decide)
  · exact (effect _ _ (separate (by decide) (by decide) (by decide))).trans spill
  · exact (effect _ _ (separate (by decide) (by decide) (by decide))).trans result

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.textAllowed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.copySha

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
