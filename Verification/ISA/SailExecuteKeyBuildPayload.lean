import SailExecuteKeyBuildPath
import BtcLean.Impl.ISA.RV64.EngineWitnessConstructedFields

/-!
  # The four live slices in the tagged verifier

  Read each slice using the destination pointer and length in
  the constructed object. In particular the shortened signature
  and the original signature are distinct fields.

  Checked claims:
  * A successful parse publishes both signature views, the actual
    key, the locking script and signing method.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (keyHashLength)
open EngineWitness.KeyHash (checkSigSP ParserEntry)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t u w y b d : State} {method : UInt8}

/-- The verifier object stores the actual engine, original full
signature, shortened signature, key, locking script and method. -/
def LiveVerifier (d : State) (h : List UInt8) (signature key : Script.Token)
    (method : UInt8) : Prop :=
  let sp := d.regs 2
  readLE d.mem (sp + 8) 1 = 1 ∧
  readLE d.mem (sp + 16) 8 = EngineWitness.window 0 ∧
  stackItem d.mem (sp + 24) = signature.data ∧
  stackItem d.mem (sp + 48) = signature.data.dropLast ∧
  stackItem d.mem (sp + 72) = key.data ∧
  stackItem d.mem (sp + 96) = Script.payToPubKeyHashScript h ∧
  (readLE d.mem (sp + 120) 4).truncate 32 = method.toBitVec.zeroExtend 32

/-- After a successful parse, the four slices in the tagged verifier
are exactly the original signature, its prefix, key and script. -/
theorem BuildPath.payload (built : BuildPath t w y b d)
    (ret : ParserReturn t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (size : h.length = 20) (ok : d.regs 10 = 0) :
    LiveVerifier d h signature key method := by
  obtain ⟨choice, _, back, _, output, _⟩ := built
  obtain ⟨ks, ss⟩ := output.slices back choice ret.1 entry
  have top : d.regs 2 = checkSigSP := output.2.2.2.1
  have tag := (output.filled ok).1
  obtain ⟨vm, full, short, keySlice, script, value⟩ := output.fields back ret.1 ok
  have keyLimit := ks.2.2.2.2
  have sigLimit := ss.2.2.2.2
  unfold LiveVerifier
  dsimp only
  rw [top]
  refine ⟨tag, vm.trans entry.engine, ?_, ?_, ?_, ?_, value⟩
  · rw [stackItem, full.1, full.2.1]
    exact ShaReply.reads ss.1 (by omega) ss.2.2.1
  · rw [stackItem, short.1, short.2.1]
    refine ShaReply.reads ss.lastOffset.1 (by rw [List.length_dropLast]; omega) ?_
    intro j hj
    rw [List.getElem_dropLast]
    exact ss.2.2.1 _ _
  · rw [stackItem, keySlice.1, keySlice.2.1]
    exact ShaReply.reads ks.1 (by omega) ks.2.2.1
  have zero : ∀ x : Word, x + 0 = x := fun x => BitVec.add_zero x
  rw [stackItem, script.2.1, zero]
  exact ShaReply.reads (by rw [keyHashLength size]; rfl)
    (by rw [keyHashLength size]; decide) (output.program back choice ret.1 entry size ok)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.BuildPath.payload

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
