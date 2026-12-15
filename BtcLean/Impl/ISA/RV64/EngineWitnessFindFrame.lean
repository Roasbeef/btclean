import BtcLean.Impl.ISA.RV64.EngineWitnessFindSlots

/-!
  # The RV64 deletion loop's write footprint

  Each auxiliary opcode read saves a link below the stack pointer.
  The deletion routine's own link lies between this word and the
  remaining local writes.

  Checked claims:
  * The two stack regions and the 25-byte output leave all seven
    saved words intact, along with the encoded pattern and images.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

/-- The loop writes its nested link, its locals after its own
return word, and the separate 25-byte output. -/
def FindFrame (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (findSP - 8) 8 a k → DisjointRead (findSP + 8) 112 a k →
    DisjointRead deletionPtr 25 a k → readLE heap a k = readLE m a k

/-- Any two sequences of loop writes have the same permitted footprint. -/
theorem FindFrame.trans {final : Memory} (before : FindFrame m heap)
    (after : FindFrame heap final) : FindFrame m final :=
  fun _ _ lo hi dst => (after _ _ lo hi dst).trans (before _ _ lo hi dst)

/-- Stores to the deletion routine's locals are within the loop footprint. -/
theorem FindFrame.locals (frame : Framed m heap (findSP + 8) 112) : FindFrame m heap :=
  fun _ _ _ hi _ => frame _ _ hi

/-- A bounded output copy is within the loop footprint. -/
theorem FindFrame.output (frame : Framed m heap deletionPtr 25) : FindFrame m heap :=
  fun _ _ _ _ dst => frame _ _ dst

/-- All immutable reads survive a scan step, including the original script. -/
theorem FindFrame.kept (frame : FindFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  have block : Storage live permissions.readable deletionPtr 25 :=
    ⟨by decide, readable (by decide),
      interval (by decide) (fun _ lo _ alive =>
        Nat.not_lt_of_le ((show 0x4000000 ≤ deletionPtr.toNat by decide).trans lo) alive.1)⟩
  exact fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
    (outside (by decide) (by decide) held gap) (block.apart held).flip

/-- The link words and both input headers lie outside all loop stores. -/
theorem FindFrame.slots (frame : FindFrame m heap) (saved : FindSlots n m) :
    FindSlots n heap := by
  unfold FindFrame at frame
  unfold FindSlots
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact saved

/-- Every byte of the largest supported pattern lies below the output. -/
theorem FindFrame.pattern (frame : FindFrame m heap) (i : Nat) (bound : i < 523) :
    heap (patternPtr + word i) = m (patternPtr + word i) := by
  have lo : DisjointRead (findSP - 8) 8 patternPtr 523 :=
    separate (by decide) (by decide) (by decide)
  have hi : DisjointRead (findSP + 8) 112 patternPtr 523 :=
    separate (by decide) (by decide) (by decide)
  have dst : DisjointRead deletionPtr 25 patternPtr 523 :=
    separate (by decide) (by decide) (by decide)
  have eq := frame _ _ (lo.field i 1 bound) (hi.field i 1 bound) (dst.field i 1 bound)
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
