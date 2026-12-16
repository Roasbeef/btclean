import BtcLean.Impl.ISA.Core.CallerMemory
import BtcLean.Impl.ISA.Core.LegacyEncodedKeyHash
import BtcLean.Impl.ISA.Core.LegacyLoader

/-!
  # Core's selected transaction before script installation

  Both targets use the same checker tail and legacy transaction. Each
  target overlays its own text, table and script segments. The scriptSig
  page is separate, so the reserved bytes already agree with the caller
  before either interpreter begins.

  Checked claims:
  * Overlaying disjoint segments retains the selected caller bytes in
    both reserved intervals, including the transaction's script buffers.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- Supply the transaction and selected checker fields in the initial memory. -/
abbrev caller (tx : Tx) (i : Nat) (coin : Coin) : CallerMemory (BitVec 64) :=
  ⟨image tx.body i coin⟩

/-- The static loader leaves the selected checker and the whole transaction
unchanged even before the unlocking page is installed. -/
theorem caller_kept {segments : List Segment} (tx : Tx) (i : Nat) (coin : Coin)
    (available : segments.all Loader.clear = true) :
    Tokenizer.Keeps region (image tx.body i coin)
      (Segment.loadWith (caller tx i coin).bytes segments) := by
  intro p inside
  have prior := Loader.keeps (fallback := image tx.body i coin) (sig := []) available p inside
  have page : ¬(p - 0x2000).toNat < 4096 := by
    unfold region at inside
    rw [BitVec.toNat_sub, show (0x2000 : BitVec 64).toNat = 0x2000 from rfl]
    omega
  rw [Loader.memory, SplitScript.install, ite_eq_right page] at prior
  exact prior

end BtcLean.Impl.ISA.Core.Legacy
