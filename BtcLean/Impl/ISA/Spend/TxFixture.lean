import BtcLean.Impl.ISA.Spend.SplitFixture
import BtcLean.Impl.ISA.Spend.TxOverlay

/-!
  # The selected input over a supplied transaction body

  The two previous script addresses and selected pointer slot remain
  authoritative even when the caller supplies the rest of the transaction.

  Checked claims:
  * The selected scriptSig and locking script retain every original byte.
  * The constructor sees the same input index, input count and scriptSig.
-/

namespace BtcLean.Impl.ISA.Spend.SplitFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old)

variable {i count : Nat} {sig pk : List UInt8} {tail : List Segment} {fallback : Memory}

/-- The locking bytes retain their original location and value. -/
theorem lockingWith (ok : Segment.ordered 0 (parts i count sig pk tail) = true) :
    ∀ j (hj : j < pk.length),
      Segment.loadWith fallback (parts i count sig pk tail) (0x9000 + word j) =
        pk[j].toBitVec := by
  intro j hj
  have incl : Segment.image 0x9000 (pk.map UInt8.toBitVec).toArray ∈
      parts i count sig pk tail := Segment.listed (i := 8) rfl
  exact (Segment.overlay incl j (by simpa [Segment.image] using hj)).trans (locking ok j hj)

/-- The unlocking bytes retain their original location and value. -/
theorem unlockingWith (ok : Segment.ordered 0 (parts i count sig pk tail) = true) :
    ∀ j (hj : j < sig.length),
      Segment.loadWith fallback (parts i count sig pk tail) (0xc000 + word j) =
        sig[j].toBitVec := by
  intro j hj
  have incl : Segment.image 0xc000 (sig.map UInt8.toBitVec).toArray ∈
      parts i count sig pk tail := Segment.listed (i := 9) rfl
  exact (Segment.overlay incl j (by simpa [Segment.image] using hj)).trans (unlocking ok j hj)

/-- The represented slice, capacity and selected pointer retain all
constructor read permissions and values from the original fixture. -/
def entryWith {permit : Word → Nat → Prop} (valid : i < count) (fit : count ≤ 2 ^ 21)
    (ok : Segment.ordered 0 (parts i count sig pk tail) = true)
    (access : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0x2000000 → permit a 8) :
    Entry permit (Segment.loadWith fallback (parts i count sig pk tail)) old 0x2000 (word i) i
      count sig.length := by
  let prior := entry valid fit ok access
  have keep {j : Nat} {a v : Word} (idx : (parts i count sig pk tail)[j]? = some (.field a v))
      (seen : Field permit (Segment.load (parts i count sig pk tail)) old a v) :
      Field permit (Segment.loadWith fallback (parts i count sig pk tail)) old a v :=
    ⟨seen.1, seen.2.1, Segment.readFieldWith ok idx⟩
  refine ⟨0x1000000, 0x4000, 0xc000, word sig.length, prior.valid, prior.fits, prior.index,
    keep (j := 1) rfl prior.size, keep (j := 0) rfl prior.data,
    keep (j := 10 + tail.length) ?_ prior.slot, keep (j := 3) rfl prior.ptr,
    keep (j := 4) rfl prior.length, keep (j := 5) rfl prior.capacity⟩
  simp [parts, Nat.add_comm 10]

end BtcLean.Impl.ISA.Spend.SplitFixture
