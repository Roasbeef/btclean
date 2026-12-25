import BtcLean.Impl.ISA.X86.CoreTapCheckRequest
import BtcLean.Impl.ISA.X86.CoreTapLeafSites
import BtcLean.Impl.ISA.X86.CoreTapRootRequest
import BtcLean.Impl.ISA.X86.CoreTaprootSpending

/-!
  # The code and the global data of Core's commitment check on x86-64

  Checked claims:
  * The code of the hash functions is intact at every point of a routine's
    work on the shared stack.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Hasher (Texts)

/-- The linked code of the five functions outside libsecp256k1. -/
abbrev commitCodes : List (Word × Array (BitVec 8)) :=
  (CoreTapLeaf.here, CoreTapLeaf.routine.code) :: CoreTapRoot.codes ++ CoreTapCheck.codes

/-- The code of the commitment check and the three global tag contexts in
the memory of the outermost caller. -/
structure Committing (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) :
    Prop where
  /-- The code is mapped. -/
  texts : Texts commitCodes p base
  /-- The context for the TapLeaf tag is a caller range. -/
  leafArea : Caller p H S base CoreTapLeaf.tagged 104
  /-- It has absorbed the prefix of the tag. -/
  leaf : Buffered base CoreTapLeaf.tagged (tagPrefix "TapLeaf")
  /-- The context for the TapBranch tag is a caller range. -/
  branchArea : Caller p H S base CoreTapBranch.tagged 104
  /-- It has absorbed the prefix of the tag. -/
  branch : Buffered base CoreTapBranch.tagged (tagPrefix "TapBranch")
  /-- The context for the TapTweak tag is a caller range. -/
  tweakArea : Caller p H S base CoreTapTweak.tagged 104
  /-- It has absorbed the prefix of the tag. -/
  tweak : Buffered base CoreTapTweak.tagged (tagPrefix "TapTweak")

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat} {base m : Memory}
  {mine : List (Word × Nat)} {k : Nat} {some : List (Word × Array (BitVec 8))}

/-- The code is intact at a later point. -/
theorem Committing.later (h : Committing p H S base) (write : UserSpan p.writable S.1 S.2)
    (work : HeapWork H S base m mine k) (sub : ∀ c ∈ some, c ∈ commitCodes) : Texts some p m :=
  ⟨fun c mem => codeLater write work (h.texts.routines c (sub c mem)),
    fun s => codeLater write work (h.texts.services s)⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
