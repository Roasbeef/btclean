import BtcLean.Impl.ISA.RV64.ExecuteWireSecond
import BtcLean.Impl.ISA.RV64.ExecuteRipemdLoop

/-!
  # The three RV64 signing digest transfer sites

  Checked claims:
  * Both 72-byte driver loops coincide.
  * The outer signing loop uses the same byte offsets on a different register pair.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.Tokenizer

variable {site src dst g : Word} {i : Nat}

private def driverSites := isa_region btcdRV64DoubleHashRaw 202 72
private def signerSite := isa_region btcdRV64CalcSignatureHash 512 72

/-- The driver's eight load and store pairs include the two increments and branch. -/
def driverBytes := driverSites.val

/-- The signer's return copy reads x7 and writes x10. -/
def signerBytes := signerSite.val

/-- All three complete loop bodies are bound to their original images. -/
theorem digestSites :
    driverBytes = ISA.region btcdRV64DoubleHashRaw 202 72 ∧
    driverBytes = ISA.region btcdRV64DoubleHashRaw 284 72 ∧
    signerBytes = ISA.region btcdRV64CalcSignatureHash 512 72 :=
  ⟨driverSites.property, (isa_region btcdRV64DoubleHashRaw 284 72).property,
    signerSite.property⟩

/-- Either driver setup enters the same checked inner loop. -/
theorem digestSite (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (safe : DisjointRead dst 32 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (offset : Nat) (which : offset = 202 ∨ offset = 284) :
    let addr := btcdRV64DoubleHashRawBase + word offset
    Mapped addr driverBytes m ∧ TextAccess p addr driverBytes.size ∧
      DisjointRead dst 32 addr driverBytes.size := by
  have eq : driverBytes = ISA.region btcdRV64DoubleHashRaw offset 72 := by
    rcases which with rfl | rfl
    · exact digestSites.1
    exact digestSites.2.1
  rw [eq]
  have bound : offset + 72 ≤ btcdRV64DoubleHashRaw.size := by
    rcases which with rfl | rfl <;> decide
  exact ⟨region_mapped mapped offset 72,
    ⟨by rcases which with rfl | rfl <;> decide, region_span ex.2 bound⟩,
    region_apart safe bound⟩

/-- The outer signer uses the checked final loop in its own image. -/
theorem digestLastSite
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead dst 32 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size) :
    let addr := btcdRV64CalcSignatureHashBase + 512
    Mapped addr signerBytes m ∧ TextAccess p addr signerBytes.size ∧
      DisjointRead dst 32 addr signerBytes.size := by
  rw [digestSites.2.2]
  exact ⟨region_mapped mapped 512 72, ⟨by decide, region_span ex.2 (off := 512)
    (len := 72) (by decide)⟩, region_apart safe (off := 512) (len := 72) (by decide)⟩

end BtcLean.Impl.ISA.RV64.Execute
