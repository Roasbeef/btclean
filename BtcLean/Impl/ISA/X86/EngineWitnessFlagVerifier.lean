import BtcLean.Impl.ISA.X86.EngineWitnessFlagCheckSig
import BtcLean.Impl.ISA.Spend.CheckSigFlags

/-!
  # The flagged x86-64 call to newBaseSigVerifier

  CHECKSIG pops both unlocking operands. Its live engine has nil
  witness pointers and the supplied consensus flags. The linked
  bit test takes the legacy path, including both clearing loops.

  Checked claims:
  * Both pops preserve the selected engine before the signature length test.
  * The legacy verifier receives the selected key and signature slices.
  * The original flags and protected regions survive the checked CALL.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m left right : Memory} {s z a : State} {flags : Script.Flags}

/-- The checked legacy call reaches the mapped verifier with the same
signature, public key, goroutine guard and constructor arguments. -/
structure VerifierCall (m : Memory) (flags : Script.Flags) (i : Nat) (sig : List UInt8)
    (signature key : Script.Token) (a t : State) : Prop where
  /-- Both linked pops and the verifier call use the reached CHECKSIG invocation. -/
  path : ∃ u, CheckSigPopped m sig signature key a u ∧
    BaseCall permissions checkFrame (window 0) u t
  /-- The call reached the linked address with the actual engine. -/
  entry : t.pc = btcdAMD64NewBaseSigVerifierBase ∧ t.regs 9 = window 0
  /-- Both three-word slices recover the exact pointer, length and capacity. -/
  words : t.regs 0 = sliceBase 0xc000 signature.byteSize sig.length key.opcode ∧
    t.regs 3 = word key.data.length ∧
    t.regs 1 = sliceCapacity signature.byteSize sig.length key.opcode ∧
    t.regs 7 = sliceBase 0xc000 0 sig.length signature.opcode ∧
    t.regs 6 = word signature.data.length ∧ t.regs 8 = sliceCapacity 0 sig.length signature.opcode
  /-- The key and signature bytes are at the two actual argument pointers. -/
  contents : (∀ j (hj : j < key.data.length), t.mem (t.regs 0 + word j) = key.data[j].toBitVec) ∧
    ∀ j (hj : j < signature.data.length), t.mem (t.regs 7 + word j) = signature.data[j].toBitVec
  /-- The constructor and its guard remain installed. -/
  loaded : CheckSigCode t.mem
  /-- The engine retains its original constructor fields. -/
  fields : ConstructorView m t.mem flags i
  /-- All live caller memory outside the allocated frame remains intact. -/
  kept : Core.Heap.Preserved live old 296 m t.mem

/-- The two linked pops preserve the selected engine fields before
the handler tests the signature length. -/
theorem ReachedCheckSig.popAndView
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    ∃ u, CheckSigPopped m sig signature key a u ∧ ConstructorView m u.mem flags i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨u, pops⟩ := call.popped check.loaded src
  refine ⟨u, pops, ?_⟩
  apply seen.after
  intro addr n read
  have fixed : FixedRead addr n := .inl read
  exact pops.path.keep (fixed.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))) fixed.dup.2.2.2.2.2.1

/-- For every consensus word the linked pops and the checked bit test
select the legacy constructor with both original argument slices. -/
theorem ReachedCheckSig.invoke (check : ReachedCheckSig m sig hash signature key s z left right a)
    (seen : ConstructorView m a.mem flags i)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ t, VerifierCall m flags i sig signature key a t := by
  obtain ⟨src, _⟩ := installedInputs seq size ok
  obtain ⟨u, pops, after⟩ := check.popAndView seen src
  obtain ⟨t, run⟩ := pops.enterWith check.loaded seq after.witness after.argument
    (btcdFlagArgument_legacy flags).2 after.taproot
  obtain ⟨words, contents, kept⟩ := pops.arguments run seq src
  refine ⟨t, ⟨u, pops, run⟩, ⟨run.pc, run.engine⟩, words, contents,
    CheckSigCode.ofImage ok kept, ?_, kept⟩
  apply after.after
  intro addr n read
  exact baseFrame run _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
