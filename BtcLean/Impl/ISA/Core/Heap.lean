import BtcLean.Impl.ISA.Core.Copy
import BtcLean.Impl.ISA.RuntimeData

/-!
  # Memory obligations at the C++ allocation boundary

  The caller marks its live bytes. These include code, input, vector
  header and caller saves. The old allocation may be released and is
  separate from those bytes. The caller supplies read and write domains
  for a new allocation. Allocator-private memory is unconstrained.

  Checked claims:
  * A fresh allocation is separate from every live range.
  * The linked byte copy into fresh storage preserves every live read.
  * Writes confined to call slots and runtime responses preserving live
    bytes compose and leave the remaining live reads and code unchanged.
-/

namespace BtcLean.Impl.ISA.Core.Heap

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

/-- A new allocation is aligned, has a representable one-past pointer,
permits reads and writes and avoids the old buffer and all live bytes. -/
def Fresh (live readable writable : Word → Prop) (old : Word) (cap : Nat)
    (ptr : Word) (n : Nat) : Prop :=
  Tokenizer.Storage live readable ptr n ∧ Span writable ptr n ∧ ptr.toNat % 16 = 0 ∧
    ptr.toNat + n < 2 ^ 64 ∧ DisjointRead ptr n old cap

/-- A call may change the caller's designated scratch slots and bytes
outside the live set. -/
def Preserved (live : Word → Prop) (sp : Word) (size : Nat) (m out : Memory) : Prop :=
  ∀ a j, Span live a j → DisjointRead sp size a j → readLE out a j = readLE m a j

variable {live readable writable : Word → Prop} {ptr src sp a old : Word}
  {n size cap j : Nat} {m heap out : Memory}

/-- The allocator cannot return storage overlapping a live range. -/
theorem Fresh.apart (alloc : Fresh live readable writable old cap ptr n)
    (span : Span live a j) : DisjointRead ptr n a j :=
  (alloc.1.apart span).flip

/-- A frame confined to scratch slots preserves other live reads. -/
theorem of_framed (frame : Framed m heap sp size) : Preserved live sp size m heap :=
  fun _ _ _ sep => frame _ _ sep

/-- The live-read guarantee composes over successive calls. -/
theorem Preserved.trans (left : Preserved live sp size m heap)
    (right : Preserved live sp size heap out) : Preserved live sp size m out :=
  fun a i h sep => (right a i h sep).trans (left a i h sep)

/-- A helper preserving the live bytes preserves all earlier frame guarantees. -/
theorem Preserved.respond (before : Preserved live sp size m heap) (keep : Keeps live heap out) :
    Preserved live sp size m out :=
  fun a i h sep => (keep.read h).trans (before a i h sep)

/-- A copy to a fresh destination cannot disturb the live bytes. -/
theorem Preserved.copy (before : Preserved live sp size m heap)
    (alloc : Fresh live readable writable old cap ptr n)
    (data : Copy.Prefix heap out src ptr n n) : Preserved live sp size m out :=
  fun a i h sep => (data.1 _ _ (alloc.apart h)).trans (before a i h sep)

/-- Each live byte outside the call slots retains its original value. -/
theorem Preserved.byte {i : Nat} (keep : Preserved live sp size m out)
    (span : Span live a j) (sep : DisjointRead sp size a j) (hi : i < j) :
    out (a + word i) = m (a + word i) := by
  have eq := keep _ _ (span.field i 1 (by omega)) (sep.field i 1 (by omega))
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Live code outside the slots remains mapped after a call. -/
theorem Preserved.mapped {code : Array (BitVec 8)} (keep : Preserved live sp size m out)
    (span : Span live a code.size) (sep : DisjointRead sp size a code.size)
    (image : Text.Mapped a code m) : Text.Mapped a code out :=
  fun i hi => (keep.byte span sep hi).trans (image i hi)

/-- The low and high words saved by the caller before entering a helper. -/
def save (m : Memory) (sp lo hi : Word) : Memory :=
  store64 (store64 m (sp + 8) hi) sp lo

/-- The two saves affect only the first sixteen bytes of the local frame. -/
theorem save_frame (m : Memory) (sp lo hi : Word) :
    Framed m (save m sp lo hi) sp 16 := by
  have first : Framed m (store64 m (sp + 8) hi) sp 16 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  intro addr width safe
  have small : Apart sp addr width := fun i h => le_trans (by decide : 8 ≤ 16) (safe i h)
  exact (small.read_store _ _).trans (first _ _ safe)

/-- Both slots contain their saved values even after the second store. -/
theorem save_words (m : Memory) (sp lo hi : Word) :
    readLE (save m sp lo hi) sp 8 = lo ∧ readLE (save m sp lo hi) (sp + 8) 8 = hi := by
  have sep : Apart sp (sp + 8) 8 := by
    simpa using DisjointRead.atOffsets sp (dst := 0) (src := 8)
      (width := 8) (count := 8) (by decide)
  exact ⟨readLE_store64 .., (sep.read_store _ _).trans (readLE_store64 ..)⟩

end BtcLean.Impl.ISA.Core.Heap
