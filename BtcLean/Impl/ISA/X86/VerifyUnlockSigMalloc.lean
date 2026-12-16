import BtcLean.Impl.ISA.X86.VerifyUnlockSigInlineReach
import BtcLean.Impl.ISA.X86.EvalSignatureRequest

/-!
  # The two linked images used by signature growth

    The direct-to-indirect path calls the capacity helper and then
  the malloc stub. The same loader supplies the active slot, which
  the checked jump reads at the reached call.

  Checked claims:
  * The capacity helper and the malloc stub remain mapped.
  * The stub's RIP-relative operand still contains the resolved target.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original caller still supplies the linked capacity helper. -/
theorem Source.resizeCode (start : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64PrevectorChangeBase coreAMD64PrevectorChange m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  exact start.loaded
    (Segment.mappedWith (i := imageIndex coreAMD64PrevectorChangeBase) (ordered small) rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

/-- The original loader supplies both the malloc stub and the concrete
contents of its jump slot after the intervening interpreter calls. -/
theorem Source.malloc (start : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64MallocPLTBase coreAMD64MallocPLT m ∧
      readLE m coreAMD64MallocSlot 8 = mallocPC := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := ordered small
  refine ⟨start.loaded (Segment.mappedWith (i := imageIndex coreAMD64MallocPLTBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide), ?_⟩
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := start
  have image := Segment.readFieldWith (fallback := supplied.bytes)
    (i := imageIndex coreAMD64MallocSlot)
    (base := coreAMD64MallocSlot) (value := mallocPC) ok rfl
  have init := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  have slot : External coreAMD64MallocSlot 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  exact (keep _ _ slot).trans ((lock.frame.1 _ _ slot.1).trans
    ((init _ _ (Core.SplitScript.apart (by decide))).trans image))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
