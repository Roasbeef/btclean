import BtcLean.Impl.ISA.RV64.Parse.HashWord

/-!
  # The hasher that Core's transaction constructor calls on RV64

  Checked claims:
  * `HashHost.frozen`: the facts survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- The code of the hasher and of the functions that call it. -/
structure HashHost (p : Permissions) (lib : Library) (m : Memory) : Prop where
  /-- The functions of the hasher. -/
  cover : lib.Covers (CoreSha.library p)
  /-- Their code. -/
  hasher : Linked p hasherImage m
  /-- The code that hashes a length. -/
  lengths : Linked p CoreTxHashRV64.image m

/-- The facts survive changes of writable bytes. -/
theorem HashHost.frozen {p : Permissions} {lib : Library} {m heap : Memory}
    (h : HashHost p lib m) (keep : Frozen p m heap) : HashHost p lib heap :=
  ⟨h.cover, h.hasher.frozen keep, h.lengths.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Parse
