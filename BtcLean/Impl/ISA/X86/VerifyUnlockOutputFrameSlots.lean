import BtcLean.Impl.ISA.X86.VerifyUnlockOutputCall

/-!
  # Nested calls below the output writer

  The direct SHA calls and the nested CompactSize call use one link
  immediately below the local amount. The latter can write further down
  the stack. Each writer has its full 4 KiB of scratch.

  Checked claims:
  * Both nested calling conventions preserve the register spills, guard and original link.
  * The nested region lies entirely within the caller's output frame.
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

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

open Eval.RowWriter

open Core.Legacy (OutputAt)

/-- The amount occupies the first word below the writer's two spills and guard. -/
def rowSP : Word := writerLink - 40

/-- The three nested calls use the same return slot. -/
def rowLink : Word := rowSP - 8

/-- Across a nested call, the writer keeps all 40 local bytes and its
own return link. The SHA receiver is the only writable area above them. -/
def RowFrame (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (scratchAt (countLink true)) 4168 a k →
    DisjointRead writerContext 104 a k → readLE heap a k = readLE m a k

/-- Composing nested writes preserves exactly the same external reads. -/
theorem RowFrame.trans {other : Memory} (h : RowFrame m heap) (g : RowFrame heap other) :
    RowFrame m other :=
  fun a k low high => (g _ _ low high).trans (h a k low high)

/-- The full nested write region is inside the outer output reservation. -/
theorem RowFrame.outer (h : RowFrame m heap) : OutputFrame m heap := by
  intro a k low high
  exact h _ _ (by simpa using low.storeField 0 4168 (by decide)) high

/-- Pushing a nested return changes neither the local slots nor any argument bytes. -/
theorem RowFrame.push (m : Memory) (link : Word) :
    RowFrame m (storeLE 8 m rowLink link) := by
  intro a k low _
  have gap : DisjointRead rowLink 8 a k := low.storeField 4160 8 (by decide)
  exact gap.read_store ..

/-- A completed nested CompactSize call leaves the outer writer's frame intact. -/
theorem RowFrame.compact (h : CompactFrame m heap true) : RowFrame m heap := by
  intro a k low high
  exact h _ _ (by simpa using low.storeField 0 4160 (by decide)) high

/-- The full 4 KiB below the direct Write link belongs to the nested stack. -/
theorem WriterReceipt.rowFrame {link : Word}
    (h : WriterReceipt bytes data rowLink link scratch s out) :
    RowFrame s.mem out.mem := by
  intro a k low high
  exact h.frame _ _ (low.storeField 64 4096 (by decide)) high

/-- The saved guard, outer index, 40-byte displacement and original return address. -/
def RowSlots (m : Memory) (j : Nat) : Prop :=
  readLE m (rowSP + 8) 8 = readLE m 0x6028 8 ∧
  readLE m (rowSP + 24) 8 = word j ∧ readLE m (rowSP + 32) 8 = word (40 * j) ∧
  readLE m (rowSP + 40) 8 = coreAMD64SignatureHashBase + 2089

/-- Every nested writer preserves these saved caller words. -/
theorem RowSlots.after (h : RowSlots m j) (frame : RowFrame m heap) : RowSlots heap j := by
  unfold RowFrame at frame
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [RowSlots, frame] using h

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
