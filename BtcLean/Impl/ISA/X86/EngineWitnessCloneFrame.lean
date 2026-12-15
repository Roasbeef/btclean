import BtcLean.Impl.ISA.X86.EngineWitnessCloneAnswer

/-!
  # The x86-64 copy helper’s preserved storage

  Checked claims:
  * The private stack and fresh grants leave the original data and
    the three high frame words intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {site : CloneArray} {space : TxCopy.Allocation p site.base (site.width * n)}

/-- After the first request only the private stack and the 232 low
local bytes can change within the original readable ranges. -/
def CloneFrame (m heap : Memory) : Prop :=
  Core.Heap.Preserved permissions.readable 0x7000 (shaScratch cloneSP + 232) m heap

/-- Consecutive changes below the high caller words preserve them jointly. -/
theorem CloneFrame.trans {out : Memory} (start : CloneFrame m heap)
    (last : CloneFrame heap out) : CloneFrame m out := Core.Heap.Preserved.trans start last

/-- Writes to local fields below BP respect the same footprint. -/
theorem CloneFrame.stack (frame : Framed m heap cloneSP 232) : CloneFrame m heap := by
  intro x n _ gap
  have localGap := gap.storeField (shaScratch cloneSP) 232 (by omega)
  rw [show (0x7000 : Word) + BitVec.ofNat 64 (shaScratch cloneSP) = cloneSP by decide] at localGap
  exact frame x n localGap

/-- The typed reply preserves all earlier caller bytes outside private scratch. -/
theorem CloneReply.kept (answer : CloneReply site n space scratch a b) :
    CloneFrame a.mem b.mem := by
  have bound : 0x4070000 ≤ site.base.toNat := by cases site <;> decide
  intro x k held gap
  apply answer.caller.2.2.2.2.2.2.2.read
  refine ⟨held.1, fun j hj => ⟨(held.2 j hj).trans_le bound, ?_⟩⟩
  exact le_trans (Nat.le_add_right _ _) (gap j hj)

/-- This reply leaves all caller words up to the beginning of its table or rows. -/
theorem CloneReply.read (answer : CloneReply site n space scratch a b)
    {x : Word} {w : Nat} (lo : cloneSP.toNat ≤ x.toNat) (hi : x.toNat + w ≤ site.base.toNat) :
    readLE b.mem x w = readLE a.mem x w :=
  answer.caller.2.2.2.2.2.2.2.read (bufferCaller (by decide) lo hi)

/-- The prologue and any such framed work together preserve the
engine, transaction, globals, descriptor bytes and executable images. -/
theorem CloneRequest.kept (start : CloneRequest body a b) (frame : CloneFrame b.mem heap) :
    Core.Heap.Preserved live old 296 a.mem heap := by
  intro x n held gap
  have oldRead : Span permissions.readable x n :=
    held.mono (fun _ h => h.1.trans_le (by decide : 0x4000000 ≤ 0x4070000))
  have original : DisjointRead cloneSP 256 x n := outside (by decide) (by decide) held gap
  have link : DisjointRead cloneSP 8 x n := by simpa using original.storeField 0 8 (by decide)
  rw [frame _ _ oldRead (outside (by decide) (by decide) held gap), start.mem, link.read_store]
  erw [(original.storeField 64 8 (by decide)).read_store, cloneInitial_frame _ _ original]

/-- The earlier initialized frame remains available at the first request. -/
theorem CloneFrame.initial : CloneFrame m m := fun _ _ _ _ => rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
