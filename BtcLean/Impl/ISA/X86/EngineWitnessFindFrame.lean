import BtcLean.Impl.ISA.X86.EngineWitnessFindSlots

/-!
  # The two writable ranges of the x86-64 deletion scan

  Checked claims:
  * Loop stores and nested calls leave the original program,
    pattern, checked images, saved caller and stack inputs intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (readByte Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {changed : Bool}

/-- A scan may write 112 local bytes, the nested link and saved BP
below them, and at most the 25 bytes of fresh output. -/
def FindFrame (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead (findSP - 8) 128 a k → DisjointRead deletedPtr 25 a k →
    readLE heap a k = readLE m a k

/-- The frame condition holds through any two consecutive scan steps. -/
theorem FindFrame.trans {final : Memory} (first : FindFrame m heap)
    (second : FindFrame heap final) : FindFrame m final :=
  fun _ _ lo hi => (second _ _ lo hi).trans (first _ _ lo hi)

/-- A bounded stack update stays within the scan footprint. -/
theorem FindFrame.locals (write : Framed m heap (findSP - 8) 128) : FindFrame m heap :=
  fun _ _ lo _ => write _ _ lo

/-- The fresh output may change without disturbing caller inputs. -/
theorem FindFrame.output (write : Framed m heap deletedPtr 25) : FindFrame m heap :=
  fun _ _ _ hi => write _ _ hi

/-- Every protected external read survives a scan step. -/
theorem FindFrame.kept (frame : FindFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  have storage : Storage live permissions.readable deletedPtr 25 :=
    ⟨by decide, (readable (by decide)).mono (fun _ h => h.2),
      interval (by decide) (fun _ lo _ alive =>
        Nat.not_lt_of_le ((show 0x4000000 ≤ deletedPtr.toNat by decide).trans lo) alive.1)⟩
  exact fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
    (storage.apart held).flip

/-- Neither the saved caller nor the five argument slots overlap
the writable portion of the scan frame. -/
theorem FindFrame.slots (frame : FindFrame m heap) (saved : FindSlots n m) :
    FindSlots n heap := by
  unfold FindFrame at frame
  unfold FindSlots
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact saved

/-- Even the longest pattern is disjoint from all allowed stores. -/
theorem FindFrame.pattern (frame : FindFrame m heap) (i : Nat) (bound : i < 523) :
    heap (patternPtr + word i) = m (patternPtr + word i) := by
  have lo : DisjointRead (findSP - 8) 128 patternPtr 523 :=
    separate (by decide) (by decide) (by decide)
  have hi : DisjointRead deletedPtr 25 patternPtr 523 :=
    separate (by decide) (by decide) (by decide)
  have eq := frame _ _ (lo.field i 1 bound) (hi.field i 1 bound)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
