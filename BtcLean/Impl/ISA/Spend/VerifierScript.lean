import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierWords

/-!
  # The active script in a returned btcd verifier

  Both targets use the same Go engine and slice layout. Script index
  one selects the second header. The switch into the locking script
  clears the code separator, so the entire 25-byte program remains.

  Checked claims:
  * Preserving the two constructor objects' fixed fields, the current
    script index and the reset separator suffices to select that program.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Memory readLE DisjointRead)
open RV64.EngineWitness (window separate)
open RV64.NewEngine (SliceAt)
open RV64.Execute (Locked)
open Tokenizer (word)

/-- The receiver selects the full second script with a zero separator. -/
structure VerifierScript (heap : Memory) : Prop where
  /-- The receiver references the original two script headers. -/
  headers : SliceAt heap (window 0 + 128) (window 1) 2 2
  /-- Execution has switched into the locking program. -/
  active : readLE heap (window 0 + 152) 8 = 1
  /-- The second header selects the complete P2PKH script. -/
  locking : SliceAt heap (window 1 + 24) 0x9000 25 25
  /-- There has been no code separator within that program. -/
  reset : readLE heap (window 0 + 168) 8 = 0

/-- The checked fixed reads transport both required slices from the
constructor return. Step supplies the current script index. -/
theorem VerifierScript.readback {m heap : Memory}
    (held : Locked (window 0) (window 1) m heap)
    (head : SliceAt m (window 0 + 128) (window 1) 2 2)
    (script : SliceAt m (window 1 + 24) 0x9000 25 25)
    (current : readLE heap (window 0 + 152) 8 = 1) :
    VerifierScript heap := by
  have fixed := RV64.EngineWitness.KeyHash.prefixFixed
  have pair (off : Nat) (limit : off + 8 ≤ 48) :
      readLE heap (window 1 + word off) 8 = readLE m (window 1 + word off) 8 := by
    apply held.1
    refine ⟨.inr ⟨off, limit, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact (show DisjointRead _ _ (window 1) 48 from
      separate (by decide) (by decide) (by decide)).field off 8 limit
  exact ⟨⟨(held.1 _ _ (fixed 128 8 (by decide))).trans head.1,
    (held.1 _ _ (fixed 136 8 (by decide))).trans head.2.1,
    (held.1 _ _ (fixed 144 8 (by decide))).trans head.2.2⟩, current,
    ⟨(pair 24 (by decide)).trans script.1, (pair 32 (by decide)).trans script.2.1,
      (pair 40 (by decide)).trans script.2.2⟩, held.2⟩

end BtcLean.Impl.ISA.Spend
