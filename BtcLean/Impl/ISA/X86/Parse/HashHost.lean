import BtcLean.Impl.ISA.BlockImages.CoreTxHashAMD64
import BtcLean.Impl.ISA.X86.Chain.Hasher

/-!
  # What Core on x86-64 needs to hash a transaction

  Checked claims:
  * `HashHost.frozen`: the facts hold after every change of writable bytes.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- The code of the hasher and of the function that hashes a length. -/
structure HashHost (p : Permissions) (lib : Library) (m : Memory) : Prop where
  /-- The functions of the hasher. -/
  cover : lib.Covers (CoreSha.library p)
  /-- Their code. -/
  hasher : Linked p hasherImage m
  /-- The code that hashes a length. -/
  lengths : Linked p CoreTxHashAMD64.image m

/-- The facts survive changes of writable bytes. -/
theorem HashHost.frozen {p : Permissions} {lib : Library} {m heap : Memory}
    (h : HashHost p lib m) (keep : Frozen (user p) m heap) : HashHost p lib heap :=
  ⟨h.cover, h.hasher.frozen keep, h.lengths.frozen keep⟩

end BtcLean.Impl.ISA.X86.Parse
