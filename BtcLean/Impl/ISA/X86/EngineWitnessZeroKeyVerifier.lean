import BtcLean.Impl.ISA.X86.EngineWitnessFlagVerifier
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyBranches

/-!
  # The x86-64 verifier call with an empty key

  The legacy constructor tests the signature length. Its other argument
  remains the exact empty slice from the second push.

  Checked claims:
  * Two successful pops and a bounded nonempty signature take the legacy call.
  * The call preserves the engine, both slices and all signature bytes.
  * The key length is zero, so there is no key byte to read.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open Spend SpendImages TokenizerImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside)
open X86.NewEngine X86.Execute

set_option maxRecDepth 65536

variable {keyOp : UInt8} {i count : Nat} {signature key : Script.Token}
  {m left right : Memory} {s z a t v : State} {flags : Script.Flags}
  {sig hash : List UInt8}

namespace KeyHash

/-- The signature bounds suffice for the checked legacy call after both pops. -/
theorem CheckSigPopped.enterWithBound {bits : Word}
    (popped : CheckSigPopped m sig signature key s t)
    (code : CheckSigCode s.mem)
    (positive : 0 < signature.data.length) (bound : signature.data.length ≤ 520)
    (program : readLE t.mem (window 0 + 392) 8 = 0)
    (flags : readLE t.mem (window 0 + 0) 4 = bits)
    (clear : ((bits.truncate 32).zeroExtend 64).getLsbD 20 = false)
    (taproot : readLE t.mem (window 0 + 424) 8 = 0) :
    ∃ v, BaseCall permissions checkFrame (window 0) t v := by
  obtain ⟨_, _, _, _, _, _, _, lo, hi, _, _, top, _, _, _, low, high, _, _, _, _, ok, _⟩ :=
    popped.path
  have nonempty : t.regs 3 ≠ 0 := by
    rw [popped.signatureWords.2.1]
    intro eq
    have nz := congrArg BitVec.toNat eq
    simp [word] at nz
    omega
  have image := Eval.preserve popped.path.trace code.handler.1 code.handler.2.1
  exact enterBaseWith image code.handler.2.1 (writable (by decide) (by decide))
    (readable (by decide)) popped.pc top ok popped.empty.1 nonempty (low.trans lo)
    (high.trans hi) (readable (by decide)) (separate (by decide) (by decide) (by decide))
    program flags clear taproot

/-- The legacy call retains the selected empty key slice, signature bytes and caller frame. -/
theorem CheckSigPopped.argumentsZeroKey
    (popped : CheckSigPopped m sig signature key s t)
    (run : BaseCall permissions checkFrame (window 0) t v)
    (positive : 0 < signature.data.length) (empty : key.data = [])
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    (v.regs 0 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
      v.regs 3 = word key.data.length ∧
      v.regs 1 = sliceCapacity signature.byteSize sig.length key.opcode ∧
      v.regs 7 = sliceBase 0xc000 0 sig.length signature.opcode ∧
      v.regs 6 = word signature.data.length ∧
      v.regs 8 = sliceCapacity 0 sig.length signature.opcode) ∧
    ((∀ j (hj : j < key.data.length),
        v.mem (v.regs 0 + word j) = key.data[j].toBitVec) ∧
      ∀ j (hj : j < signature.data.length),
        v.mem (v.regs 7 + word j) = signature.data[j].toBitVec) ∧
    Core.Heap.Preserved live old 296 m v.mem := by
  have frame := baseFrame run
  have kept : Core.Heap.Preserved live old 296 m v.mem := by
    intro a n live gap
    exact (frame a n (outside (by decide) (by decide) live gap)).trans
      (popped.kept a n live gap)
  have first := run.signature.1.trans popped.signatureWords.1
  have second := run.key.1.trans popped.keyWords.1
  refine ⟨
    ⟨second, run.key.2.1.trans popped.keyWords.2.1, run.key.2.2.trans popped.keyWords.2.2,
      first, run.signature.2.1.trans popped.signatureWords.2.1,
      run.signature.2.2.trans popped.signatureWords.2.2⟩, ?_, kept⟩
  have away : DisjointRead checkFrame 1400 0xc000 sig.length :=
    outside (by decide) (by decide) src.backing src.outside.1
  obtain ⟨a, sa, ha⟩ := popped.first.source positive
  rw [first]
  exact ⟨fun j hj => False.elim (by simp [empty] at hj),
    fun j hj => (frame.byte (sa.symm ▸ away.field a _ ha) hj).trans
      (popped.first.contents j hj)⟩

end KeyHash

namespace WithWitness

open KeyHash

/-- The real CHECKSIG entry calls the legacy verifier with the exact empty
key, signature and constructor fields for these consensus flags. -/
theorem ReachedCheckSig.invokeZeroKey
    (check : ReachedCheckSig m sig hash signature ⟨keyOp, []⟩ s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : ZeroKeyPush sig signature keyOp) (size : hash.length = 20)
    (positive : 0 < signature.data.length) :
    ∃ t, VerifierCall m flags i sig signature ⟨keyOp, []⟩ a t := by
  obtain ⟨src, _⟩ := installedInputsZeroKey seq size ok
  obtain ⟨u, pops, after⟩ := check.popAndView seen src
  obtain ⟨_, _, _, _, bound, _⟩ := seq
  obtain ⟨t, run⟩ := pops.enterWithBound check.loaded positive bound after.witness after.argument
    (btcdFlagArgument_legacy flags).2 after.taproot
  obtain ⟨words, contents, kept⟩ := pops.argumentsZeroKey run positive rfl src
  refine ⟨t, ⟨u, pops, run⟩, ⟨run.pc, run.engine⟩, words, contents,
    CheckSigCode.ofImage ok kept, ?_, kept⟩
  apply after.after
  intro addr n read
  exact baseFrame run _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end WithWitness

end BtcLean.Impl.ISA.X86.EngineWitness
