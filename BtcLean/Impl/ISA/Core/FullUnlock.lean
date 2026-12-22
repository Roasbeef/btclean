import BtcLean.Impl.ISA.Core.LegacyLoaderEntry

/-!
  # An external unlocking buffer for the consensus script bound

  The original caller fits 3,840 bytes after the object on the same
  page. A prevector can also point to a separate allocation. Put the
  external bytes after the locking buffer and below all linked text.
  The verifier receives the same object address on both processors.

  Checked claims:
  * All 10,000 bytes fit independently of the size of the locking script.
  * Only the unlocking object and its external allocation are replaced.
  * Reading the header and then the buffer recovers the supplied bytes.
-/

namespace BtcLean.Impl.ISA.Core.FullUnlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open RV64.EngineWitness (Segment interval)
open Tokenizer (Keeps word)

/-- The full unlocking buffer starts beyond the largest locking buffer. -/
def src : Word := 0x14000

private def parts (sig : List UInt8) : List Segment :=
  [.field 0x2000 src, .field 0x2008 (word sig.length),
    .field 0x201c (word (sig.length + 29)), .image src (sig.map UInt8.toBitVec).toArray]

/-- Replace the unlocking prevector and its storage in the supplied memory. -/
def install (m : Memory) (sig : List UInt8) : Memory :=
  Segment.loadWith m (parts sig)

/-- This address is outside both the header and the three pages
reserved for the external bytes. -/
def outside (x : Word) : Prop :=
  (x.toNat < 0x2000 ∨ 0x2024 ≤ x.toNat) ∧ (x.toNat < 0x14000 ∨ 0x17000 ≤ x.toNat)

variable {sig : List UInt8} {a : Word} {n : Nat}

/-- Any interval avoiding both reservations consists of preserved bytes. -/
theorem span (ok : a.toNat + n ≤ 2 ^ 64 ∧
    (a.toNat + n ≤ 0x2000 ∨ 0x2024 ≤ a.toNat) ∧
    (a.toNat + n ≤ 0x14000 ∨ 0x17000 ≤ a.toNat)) :
    RV64.Span outside a n :=
  interval ok.1 fun _ _ _ => by unfold outside; omega

/-- Loading a bounded script preserves every byte outside the two regions. -/
theorem keep (m : Memory) (short : sig.length ≤ 10000) :
    Keeps outside m (install m sig) := by
  intro x h
  apply Segment.outsideWith
  intro part mem
  unfold outside at h
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change 8 ≤ (x - 0x2000).toNat
    rw [BitVec.toNat_sub, show (0x2000 : Word).toNat = 0x2000 by rfl]
    omega
  · change 8 ≤ (x - 0x2008).toNat
    rw [BitVec.toNat_sub, show (0x2008 : Word).toNat = 0x2008 by rfl]
    omega
  · change 8 ≤ (x - 0x201c).toNat
    rw [BitVec.toNat_sub, show (0x201c : Word).toNat = 0x201c by rfl]
    omega
  · change (sig.map UInt8.toBitVec).toArray.size ≤ (x - src).toNat
    rw [List.size_toArray, List.length_map, BitVec.toNat_sub, show src.toNat = 0x14000 by rfl]
    omega

/-- The biased size and external pointer select the exact caller bytes. -/
theorem scripts (m : Memory) (short : sig.length ≤ 10000) :
    Storage (install m sig) 0x2000 src sig.length ∧
      ScriptRange (install m sig) src (src + word sig.length) sig := by
  have ok : Segment.ordered 0 (parts sig) = true := by
    simp only [parts, Segment.ordered, Segment.field, Segment.image, List.size_toArray,
      List.length_map, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by decide, by decide, by decide, ⟨by decide, ?_⟩, trivial⟩
    change 0x14000 + sig.length ≤ 2 ^ 64
    omega
  exact ⟨.inr ⟨SequenceScript.readSizeWith (i := 2) ok rfl (by omega),
    Segment.readFieldWith (i := 0) ok rfl⟩,
    SequenceScript.scriptWith (i := 3) ok rfl short (by decide)⟩

end BtcLean.Impl.ISA.Core.FullUnlock
