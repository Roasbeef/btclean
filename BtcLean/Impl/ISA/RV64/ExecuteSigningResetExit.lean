import BtcLean.Impl.ISA.RV64.ExecuteSigningResetWords

/-!
  # The checked SHA-256 counter stores and return

  Checked claims:
  * Both doublewords are zeroed.
  * The return follows the actual incoming link to driver offset 100.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The final stores reset the block cursor and byte count. -/
def shaResetCounters (m : Memory) (ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 m (ptr + 96) 0) (ptr + 104) 0

/-- The method clears both counters and returns through the current
link without changing its receiver pointer or caller stack. -/
theorem resetReturn (mapped : Mapped btcdRV64ShaResetBase btcdRV64ShaReset m)
    (ex : TextAccess p btcdRV64ShaResetBase btcdRV64ShaReset.size)
    (safe : DisjointRead (r 10) 120 btcdRV64ShaResetBase btcdRV64ShaReset.size)
    (write : Span p.writable (r 10) 120) (aligned : (r 10).toNat % 8 = 0)
    (link : r 1 = btcdRV64DoubleHashRawBase + 100) :
    RunToRet (some p) ⟨btcdRV64ShaResetBase + 204, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 100 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.mem = shaResetCounters m (r 10)) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ShaResetBase btcdRV64ShaReset.size) :=
    Need.some.mpr ex
  rv_block mapped
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have first := mapped.afterStore 8 0 (safe.storeField 96 8 (by decide))
  rv_block first
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have second := first.afterStore 8 0 (safe.storeField 104 8 (by decide))
  rv_block second
  rw [link]
  exact ⟨by decide, trivial, trivial, trivial, rfl⟩

/-- Only the first 32 bytes of the state are written by the IV stores. -/
theorem resetWords_frame (m : Memory) (ptr : Word) :
    Framed m (resetWords m ptr) ptr 32 := by
  intro a n gap
  erw [resetWords, (gap.storeField 28 4 (by decide)).read_store,
    (gap.storeField 24 4 (by decide)).read_store, (gap.storeField 20 4 (by decide)).read_store,
    (gap.storeField 16 4 (by decide)).read_store, (gap.storeField 12 4 (by decide)).read_store,
    (gap.storeField 8 4 (by decide)).read_store, (gap.storeField 4 4 (by decide)).read_store,
    (show DisjointRead ptr 4 _ _ from by simpa using gap.storeField 0 4 (by decide)).read_store]

/-- The final writes lie within bytes 96 through 111 of the digest. -/
theorem shaResetCounters_frame (m : Memory) (ptr : Word) :
    Framed m (shaResetCounters m ptr) (ptr + 96) 16 := by
  intro a n gap
  have tail := gap.storeField 8 8 (by decide)
  rw [BitVec.add_assoc] at tail
  erw [shaResetCounters, tail.read_store,
    (show DisjointRead (ptr + 96) 8 _ _ from by
      simpa using gap.storeField 0 8 (by decide)).read_store]

end BtcLean.Impl.ISA.RV64.Execute
