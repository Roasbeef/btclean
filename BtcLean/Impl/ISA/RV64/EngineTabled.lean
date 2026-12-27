import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.EngineRefusal

/-!
  # The table of spent outputs in the new engine on RV64

  NewEngine puts the answer of the source into a table. A Taproot signature hash reads it.

  Checked claims:
  * None. This file has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.FetchPrevOut (GivesTable GivesOutput ViaTable ViaFetch)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine at `vm` has the table `q` with `n` entries. The table is a new object, and its
entry for the signed input is `out`. -/
structure Tabled (p : Permissions) (live : Word → Prop) (old : Word) (r : Nat → Word)
    (n out vm q : Word) (m : Memory) : Prop where
  /-- The table is a new object. -/
  fresh : Allocated p live (lookup old) q (8 * n.toNat)
  /-- The engine has the slice of the table. -/
  slice : readLE m (vm + 104) 8 = q ∧ readLE m (vm + 112) 8 = n ∧ readLE m (vm + 120) 8 = n
  /-- The entry of the signed input. -/
  entry : readLE m (cell r q) 8 = out

end BtcLean.Impl.ISA.RV64.NewEngine
