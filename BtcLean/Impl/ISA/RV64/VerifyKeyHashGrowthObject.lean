import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthTransfer

/-!
  # The RV64 external signature script object

  After copying the header Core installs the new representation in
  three stores. The old inline header is now held by the allocation.

  Checked claims:
  * The writes install the data pointer, capacity and biased count.
  * All three fields read back correctly without disturbing other memory.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {cap : Nat}

/-- Publish the fresh data pointer, the allocated capacity and then
the original length with the external-storage bias. -/
def growthObject (m : Memory) (width cap : Nat) : Memory :=
  let m := store64 m (pushObject + 0) signatureBuffer
  let m := storeLE 4 m (pushObject + 8) (word cap)
  storeLE 4 m (pushObject + 28) (word (width + 29))

/-- The metadata occupies only the original 32-byte object. -/
theorem growthObject_frame (m : Memory) (width cap : Nat) :
    Framed m (growthObject m width cap) pushObject 32 := by
  unfold growthObject
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- Reading the completed metadata recovers the original count
with its bias, the fresh pointer and the actual allocated capacity. -/
theorem growthObject_fields (m : Memory) (few : width ≤ 3) (bound : cap ≤ 784) :
    readLE (growthObject m width cap) (pushObject + 28) 4 = word (width + 29) ∧
    readLE (growthObject m width cap) pushObject 8 = signatureBuffer ∧
    readLE (growthObject m width cap) (pushObject + 8) 4 = word cap := by
  unfold growthObject
  rw [readStoredSize, (Spend.signatureWord (by omega : width + 29 ≤ 784)).1,
    DisjointRead.read_store (away (by decide)), DisjointRead.read_store (away (by decide)),
    show pushObject + 0 = pushObject from rfl, Scan.read_eight,
    DisjointRead.read_store (away (by decide)),
    readStoredSize, (Spend.signatureWord bound).1]
  exact ⟨rfl, rfl, rfl⟩

/-- After the header copy, the three linked stores publish external
storage and jump to the common guard check. -/
theorem publishGrowth
    (mapped : Text.Mapped coreRV64PrevectorChangeBase coreRV64PrevectorChange m)
    (ex : TextAccess permissions coreRV64PrevectorChangeBase coreRV64PrevectorChange.size)
    (held : GrowthLive r q) (room : q 9 = word cap) (count : q 18 = word (width + 29))
    (ptr : q 20 = signatureBuffer) :
    CheckedArrives permissions ⟨coreRV64PrevectorChangeBase + 134, q, m⟩ (fun t =>
      t.pc = coreRV64PrevectorChangeBase + 46 ∧ GrowthLive r t.regs ∧
      t.mem = growthObject m width cap) := by
  have obj := held.2.1
  rv_window mapped ex
  rv_stores mapped ex as saved with [obj, room, count, ptr]
  exact ⟨_, .refl, rfl, held, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
