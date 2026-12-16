import BtcLean.Impl.ISA.X86.EvalLegacyInputEmpty
import BtcLean.Impl.ISA.X86.VerifyUnlockInputLength

/-!
  # The empty script's stack slots

  The temporary object starts at offset 512. Its last four bytes
  encode zero. The saved input offset is below both vector stores.

  Checked claims:
  * Only the 32-byte object and the return address change.
  * The helper can read both the correct link and the cleared size.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

/-- The cleared object and pushed link are the only caller writes
before the empty script length enters the CompactSize helper. -/
theorem emptyScriptEffect (m : Memory) (base : Word) (a : Word) (k : Nat)
    (link : DisjointRead writerLink 8 a k) (obj : DisjointRead (hashSP + 512) 32 a k) :
    readLE (emptyScriptFrame m hashSP base) a k = readLE m a k := by
  have first : DisjointRead (hashSP + 512) 8 a k := by simpa using obj.storeField 0 8 (by decide)
  have second : DisjointRead (hashSP + 520) 8 a k := obj.storeField 8 8 (by decide)
  have third : DisjointRead (hashSP + 528) 8 a k := obj.storeField 16 8 (by decide)
  have last : DisjointRead (hashSP + 536) 8 a k := obj.storeField 24 8 (by decide)
  unfold emptyScriptFrame
  exact (link.read_store ..).trans ((last.read_store ..).trans ((third.read_store ..).trans
    ((second.read_store ..).trans (first.read_store ..))))

/-- Both caller writes fit below the receiver and leave the protected
input selection, count, pointers and mode slots alone. -/
theorem emptyScriptFrame_live (m : Memory) (base : Word) :
    let heap := emptyScriptFrame m hashSP base
    InputFrame m heap ∧ Scan.Framed m heap writerLink 632 := by
  refine ⟨fun a k lo _ hi => emptyScriptEffect m base a k (lo.storeField 4160 8 (by decide))
    (hi.storeField 440 32 (by decide)), ?_⟩
  intro a k gap
  exact emptyScriptEffect m base a k (by simpa using gap.storeField 0 8 (by decide))
    (gap.storeField 520 32 (by decide))

/-- The last four bytes are zero and the link points to the test of
that field at offset 750. -/
theorem emptyScriptFrame_slots (m : Memory) (base : Word) :
    let heap := emptyScriptFrame m hashSP base
    readLE heap writerLink 8 = base + 750 ∧ readLE heap (hashSP + 540) 4 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [emptyScriptFrame, writerLink, Scan.read_eight]
  have link : DisjointRead writerLink 8 (hashSP + 540) 4 :=
    separate (by decide) (by decide) (by decide)
  unfold writerLink at link
  rw [emptyScriptFrame]
  rw [link.read_store]
  simp (disch := decide +kernel) only [readLE, storeLE, ite_eq_left]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
