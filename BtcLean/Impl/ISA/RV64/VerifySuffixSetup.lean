import BtcLean.Impl.ISA.RV64.VerifySuffixResources
import BtcLean.Impl.ISA.RV64.VerifySequenceSetup

/-!
  # RV64 setup independently of how the unlocking script ends

  Checked claims:
  * The initial unlocking call receives stack storage, reader bounds
    and a copy helper for every successfully decoded token.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full

open BtcLean.Impl.Btcd.RiscV
open SpendImages EvalImages Verify
open Core.FullUnlock (src install keep span)
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (regs live frames access readable kept)
open Flagged (registers)
open BtcLean.Script (Flags)
open Tokenizer (word)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {sig pk : List UInt8}
variable (short : sig.length ≤ 10000) (small : pk.length ≤ 10000)
include short small

/-- The external bytes, tables and resolved copy routines supply the
sequence invariant without requiring that every byte tokenize. -/
theorem suffixSetup {flags : Flags} {s : State}
    (call : EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 224
      (registers flags 10) 216 s)
    (intact : Intact (registers flags) sp 0xc0ffee (memory sig pk) s.mem) :
    Eval.Payload.Sequence.Setup permissions live s.mem s.regs 0 0x5300 (child sp)
      0x6028 0xc0ffee src (src + word sig.length) sig := by
  let r := registers flags
  have obj := loaded short small
  have env := environment short small
  have copy := suffixResources short small flags
  have dst := call.2.2.1
  have input := call.2.2.2.1
  have fields : Fields sp (r 15) s.regs :=
    ⟨.inl call.2.2.2.2.2.2.2.1, call.2.2.2.2.2.2.2.2.1⟩
  have lock : Locking permissions (memory sig pk) (0 + coreRV64EvalScriptBase) sp (r 15)
      0x6028 (r 10) src (src + word sig.length) sig := unlocking short small
  have prog := lock.programAt (r := r) (bias := 0) obj frames env call (by decide) fields intact.1
  have inputs := copy.inputsAt env dst fields intact
  have loc : src.toNat = 0x14000 := rfl
  have script : Span live src sig.length := kept (by omega)
  have reader := copy.reader (s := s) (kept (by decide +kernel)) script intact.1
  have policy : s.regs 12 &&& 64 = 0 := by
    rw [call.2.2.2.2.1]
    exact (Flagged.masks flags).2.2.1
  have tables : PairTables permissions live (memory sig pk) 0 sp (r 15) :=
    suffixTables short small
  refine ⟨prog, reader, inputs, kept (by decide +kernel), tables.afterAt copy dst fields intact.1,
    readable (by omega), short, policy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [input, show registers flags 10 = regs 10 from rfl]
    exact kept (by decide)
  · rw [input, show registers flags 10 = regs 10 from rfl]
    exact away (by decide)
  · rw [dst, input]
    exact lock.object.1.storeField 56 24 (by decide)
  · rw [dst]
    exact lock.script.1.storeField 56 24 (by decide)
  · intro token _
    have lib : PairLibrary permissions live 0 0x5300 sp (r 15) (memory sig pk)
        token.data.length := suffixLibrary short small _
    exact lib.afterAt dst fields intact.1

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Full
