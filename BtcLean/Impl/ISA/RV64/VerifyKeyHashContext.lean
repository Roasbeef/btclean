import BtcLean.Impl.ISA.RV64.VerifyKeyHashServices
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFixture

/-!
  # RV64 Core services at the first P2PKH opcode

  Execution of the unlocking pushes can change the heap. The
  verifier preserves the locking object, the reader, the growth
  constants and the resolved library binding.

  Checked claims:
  * The second call has the original locking program and every
    library binding needed to copy the inherited key.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.Btcd.RiscV (Word readLE State)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept bounded)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The preserved caller supplies the entire locking interpreter
context and the resolved copy function for each payload length. -/
theorem lockingContext {sig tail : List UInt8} {op : UInt8} {s : State}
    (small : (op :: tail).length ≤ 10000)
    (call : EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 s)
    (keep : ∀ a k, Protected live sp low (regs 15) a k →
      readLE s.mem a k = readLE (memory sig (op :: tail)) a k) :
    Eval.Payload.Sequence.Context permissions live s.mem s.regs 0 0x5300 (child sp)
      0x6028 0xc0ffee 0x10000 (0x10000 + word (op :: tail).length) (op :: tail) ∧
    ∀ n, Eval.Payload.AppendLibrary permissions live 0 0x5300 (child sp) s.regs s.mem n := by
  have zero := copy (sig := sig) small
  have suf := suffix (sig := sig) small []
  have leg := legacy (sig := sig) small
  obtain ⟨apart, readable, script⟩ := range small
  have now := leg.loaded (loaded small) frames gaps.write keep
  have init := leg.restore gaps.write zero.reserved.image suf.key.2 (environment small) keep
  have pk := locking (sig := sig) small
  have here := pk.protectedReads gaps.write ⟨kept (by decide), away (by decide), pk.object⟩
    ⟨script, apart, pk.script⟩ (kept (by decide +kernel)) suf.cell keep
  have help := zero.protectedReads init gaps.write (kept (by decide +kernel))
    gaps.inverse gaps.maximum keep
  have lib := fun n => (library small n).protectedReads gaps.write gaps.slot keep
  refine ⟨setupLockingScript now frames init (by decide) here readable script
    (kept (by decide +kernel)) (kept (by decide +kernel)) help
    ((tables small).protectedReads gaps.overflow keep) (fun _ _ => lib _) small call, ?_⟩
  exact fun n => (lib n).after call (fun _ _ _ => rfl)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
