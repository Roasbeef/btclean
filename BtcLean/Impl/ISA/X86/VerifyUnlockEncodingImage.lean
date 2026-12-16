import BtcLean.Impl.ISA.X86.VerifyUnlockFindReturned
import BtcLean.Impl.ISA.X86.EvalEncodingFree

/-!
  # The resolved release slot after signature deletion

  The loader fixes both the free PLT and its relocated slot. All
  transfers through the earlier deletion fit in either the child
  stack frame or the direct script object.

  Checked claims:
  * The actual free stub still jumps to the fixture's free service.
  * The public caller retains the original text through FindAndDelete.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked deallocation image and its bound jump slot come from
the same original loader as the signature builder. -/
theorem Source.freeCode (start : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64FreePLTBase coreAMD64FreePLT m ∧
      readLE m coreAMD64FreeSlot 8 = freePC := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := ordered small
  refine ⟨start.loaded (Segment.mappedWith (i := imageIndex coreAMD64FreePLTBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide), ?_⟩
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := start
  have image := Segment.readFieldWith (fallback := supplied.bytes)
    (i := imageIndex coreAMD64FreeSlot)
    (base := coreAMD64FreeSlot) (value := freePC) ok rfl
  have init := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  have slot : External coreAMD64FreeSlot 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  exact (keep _ _ slot).trans ((lock.frame.1 _ _ slot.1).trans
    ((init _ _ (Core.SplitScript.apart (by decide))).trans image))

/-- The returned script occupies 32 bytes of scratch already reserved
by the caller, so loading all original code and bindings still works. -/
theorem AtFindReturn.source
    (h : AtFindReturn hash signature key ptr address array buffer v u last s t done out) :
    Source hash out.mem := by
  obtain ⟨_, _, _, built⟩ := h.scan.start.1
  exact built.pushed.source.after fun a k ext => h.writes a k
    (ext.2.storeField 3592 288 (by decide)) (ext.2.storeField 3928 32 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
