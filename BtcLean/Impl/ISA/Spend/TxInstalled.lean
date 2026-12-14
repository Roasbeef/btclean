import BtcLean.Impl.ISA.Spend.TxFixture

/-!
  # Reusing linked proofs in a richer transaction memory

  Reloading a list of ordered segments should not change the observed
  memory. This condition covers both the historical zero-filled fixture
  and a caller with a transaction in the gaps.

  Checked claims:
  * Both loaders satisfy the same installed-byte condition.
  * Installed code, fields, opcodes and both script slices read back unchanged.
  * The constructor still receives the selected input pointer, length and capacity.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word RecordsMapped)
open RV64.EngineWitness (Segment old)

namespace RV64.EngineWitness.Segment

/-- Reinstalling the ordered components over memory leaves every byte untouched. -/
structure Installed (m : Memory) (parts : List Segment) : Prop where
  /-- The components are ordered, disjoint and do not wrap. -/
  ok : ordered 0 parts = true
  /-- Every original component is present in memory. -/
  same : loadWith m parts = m

namespace Installed

variable {parts : List Segment} {i : Nat} {seg : Segment} {m fallback : Memory}

/-- Loading the listed components over any fallback installs them. -/
theorem overlay (ok : ordered 0 parts = true) : Installed (loadWith fallback parts) parts := by
  refine ⟨ok, ?_⟩
  funext x
  unfold loadWith
  split <;> rfl

/-- The old zero-filled loader installs the same components. -/
theorem stock (ok : ordered 0 parts = true) : Installed (load parts) parts := by
  rw [← loadWith_zero]
  exact overlay ok

/-- Each byte of each installed segment agrees with its source. -/
theorem installed (h : Installed m parts) (mem : seg ∈ parts) (j : Nat) (hj : j < seg.size) :
    m (seg.start + word j) = seg.byte j :=
  h.same ▸ installedWith (fallback := m) h.ok mem j hj

/-- A listed linked image is available at its exact address. -/
theorem mapped {base : Word} {code : Array (BitVec 8)} (h : Installed m parts)
    (idx : parts[i]? = some (image base code)) : Text.Mapped base code m :=
  h.same ▸ mappedWith (fallback := m) h.ok idx

/-- Reading a listed field returns the entire little-endian word. -/
theorem readField {base value : Word} (h : Installed m parts)
    (idx : parts[i]? = some (field base value)) : readLE m base 8 = value :=
  h.same ▸ readFieldWith (fallback := m) h.ok idx

/-- Reading a listed opcode table yields the records of the linked image. -/
theorem records {base : Word} {data : Array (BitVec 256)} (h : Installed m parts)
    (idx : parts[i]? = some (table base data)) : RecordsMapped base data m :=
  h.same ▸ recordsWith (fallback := m) h.ok idx

end Installed

end RV64.EngineWitness.Segment

namespace Spend.SplitFixture

variable {i count : Nat} {sig pk : List UInt8} {tail : List Segment} {m : Memory}

/-- Every locking script byte refers to the caller's original script. -/
theorem lockingIn (h : Segment.Installed m (parts i count sig pk tail)) :
    ∀ j (hj : j < pk.length), m (0x9000 + word j) = pk[j].toBitVec :=
  h.same ▸ lockingWith (fallback := m) h.ok

/-- Every unlocking script byte refers to the selected input's original script. -/
theorem unlockingIn (h : Segment.Installed m (parts i count sig pk tail)) :
    ∀ j (hj : j < sig.length), m (0xc000 + word j) = sig[j].toBitVec :=
  h.same ▸ unlockingWith (fallback := m) h.ok

/-- The same addresses give the constructor its input index, count and script fields
in any memory containing the original segments. -/
def entryIn {permit : Word → Nat → Prop} (valid : i < count) (fit : count ≤ 2 ^ 21)
    (h : Segment.Installed m (parts i count sig pk tail))
    (access : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0x2000000 → permit a 8) :
    Entry permit m old 0x2000 (word i) i count sig.length :=
  let e := entryWith (fallback := m) valid fit h.ok access
  ⟨0x1000000, 0x4000, 0xc000, word sig.length, e.valid, e.fits, e.index,
    h.same ▸ e.size, h.same ▸ e.data, h.same ▸ e.slot,
    h.same ▸ e.ptr, h.same ▸ e.length, h.same ▸ e.capacity⟩

end Spend.SplitFixture

end BtcLean.Impl.ISA
