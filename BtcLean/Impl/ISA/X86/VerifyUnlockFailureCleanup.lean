import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanExit
import BtcLean.Impl.ISA.X86.VerifyStackReturnNull
import BtcLean.Impl.ISA.X86.VerifyOverBranch

/-!
  # Restoring the x86-64 verifier after EQUALVERIFY

  The two interpreter returns preserve the original top-level
  return address and thread guard as external reads. The present
  status and reader link are outside them.

  Checked claims:
  * The retained caller supplies the original VerifyScript code,
    release image and both guard values needed for cleanup.
  * Both the array bounds and the null result are still present
    after the interpreter returns.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

variable {t endAt : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

private theorem outsideUnlock {deep : Bool} (source : Source hash m deep)
    (safe : ExternalAt deep a n) (lo : 0x3000 ≤ a.toNat) :
    readLE m a n = readLE (memory (Script.payToPubKeyHashScript hash)) a n := by
  obtain ⟨sig, _, _, _, _, _, s, origin, keep⟩ := source
  have frame := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  exact (keep a n safe).trans ((origin.frame.1 _ _ safe.1).trans
    (frame _ _ (Core.SplitScript.apart ⟨safe.1.1.1, .inr lo⟩)))

/-- The original caller link at 0x5000, the thread guard and the
linked verifier and sized-delete images all survive to cleanup. -/
theorem Source.cleanup {deep : Bool} (source : Source hash m deep) (saved : Caller m)
    (size : hash.length = 20) :
    Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee 0x5000 registers m ∧
      Mapped (coreAMD64VerifyScriptBase + 1216) failureCode m ∧
      UserSpan permissions.executable (coreAMD64VerifyScriptBase + 1216) failureCode.size := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have full := source.loaded (verifier small) (executable (by decide) (by decide +kernel))
    (held (by decide +kernel)) (by decide)
  have ex : UserSpan permissions.executable coreAMD64VerifyScriptBase coreAMD64VerifyScript.size :=
    executable (by decide) (by decide +kernel)
  have tail := region_mapped full 1216 43
  have tex := region_span ex (by decide +kernel : 1216 + 43 ≤ coreAMD64VerifyScript.size)
  rw [← failureCode_eq] at tail tex
  have prefixMap := region_mapped full 0 873
  rw [BitVec.add_zero, ← part_eq] at prefixMap
  have initial := SequencePool.caller small
  have safe : ExternalAt deep (sp + 2632#64) 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      by cases deep <;> exact separate (by decide) (by decide) (by decide)⟩
  have guard : ExternalAt deep (0x6000 + 40) 8 :=
    ⟨externalGuard.1, by cases deep <;> exact separate (by decide) (by decide) (by decide)⟩
  have del := source.loaded
    (RV64.EngineWitness.Segment.mappedWith (i := imageIndex coreAMD64SizedDeleteBase)
      (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)
  exact ⟨⟨⟨prefixMap, executable (by decide) (by decide +kernel), held (by decide +kernel)⟩,
    ⟨del, executable (by decide) (by decide +kernel), held (by decide +kernel)⟩,
    readable (by decide), writable (by decide) (by decide), held (by decide),
    by decide, rfl, ⟨readable (by decide), safe.1.2.2,
      (outsideUnlock source safe (by decide)).trans initial.2, by decide⟩,
    saved.1, readable (by decide), externalGuard.1.2.2, held (by decide),
    (outsideUnlock source guard (by decide)).trans initial.1⟩, tail, tex⟩

omit supplied in
/-- An equality failure returns with three occupied slots. The
last pointer is null, so only the first two payloads need deletion. -/
theorem BooleanResult.emptyTop
    (h : BooleanResult hash signature key array ptr address v u t)
    (wrong : Hash160.hash160 key ≠ hash) :
    Core.Output.Header (failedMemory t.mem) (sp + 1984#64) array (array + 72) (array + 96) ∧
      readLE (failedMemory t.mem) (array + 48) 8 = 0 := by
  have main : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have err : DisjointRead (registers 9) 4 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have high {a n} (area : Span live a n) : DisjointRead a n (array + 48) 8 :=
    (h.pair.2.2.apart (prior _ area)).flip.field 48 8 (by decide)
  refine ⟨h.header.after fun i hi =>
    failedRead _ (main.field i 8 hi) (err.field i 8 hi), ?_⟩
  rw [failedRead _ (high (held (by decide))) (high (held (by decide)))]
  have item := h.item.1.1
  simpa [booleanPtr, wrong] using item

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
