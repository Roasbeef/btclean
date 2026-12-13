import BtcLean.Impl.ISA.RV64.GetOpBody
import BtcLean.Impl.ISA.Core.Output

/-!
  # The RV64 reader with a data vector

  The linked code checks whether the previous vector has any contents
  before setting its finish pointer. It does this even for empty scripts.

  Checked claims:
  * With a non-null output vector the reader clears it before parsing.
  * Rejected reads and ordinary opcodes reach the guard check. Complete
    pushes reach the capacity test with a checked payload span.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core.Output (mark reset clear)

set_option maxRecDepth 8192

variable {vec base p stop : Word} {w : Area} {m : Memory} {initial : Nat → Word}
  {bytes : List UInt8}

/-- Starting at the invalid opcode store with a vector, the reader
clears the vector, then parses up to the guard or the capacity check. -/
theorem parseVector (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : HeldAt vec w initial (put r 8 (r 10))) (cursor : readLE m w.iter 8 = p)
    (last : r 11 = stop) (marker : r 15 = 0xff)
    (nonnull : vec ≠ 0) (safe : w.Away vec 24)
    (imageSafe : DisjointRead vec 24 base coreRV64GetOp.size)
    (data : DisjointRead vec 24 p bytes.length) :
    Arrives ⟨base + 40, r, m⟩ (Parsed vec base w initial (reset w m vec) p bytes) := by
  have hm := layout.2.2.1
  have dst : r 12 = w.dst := held.2.2.1
  have arg : r 13 = vec := held.2.2.2.1
  rv_block hm
  rw [dst, marker]
  have fields := layout.1.reset cursor
  have image := layout.mapped fields.1
  rv_block image
  rw [arg, ite_eq_right (by simpa using nonnull)]
  rv_block image
  rw [arg]
  obtain ⟨ready, output⟩ := Output.reset_layout layout cursor safe imageSafe data
  have fieldsAt {out} (same : reset w m vec = out) : w.Fields (reset w m vec) out p 0xff :=
    by subst out; exact output
  by_cases empty : readLE (mark w m) (vec + 8) 8 = readLE (mark w m) vec 8
  · rw [ite_eq_left (by simpa [mark] using empty)]
    exact parse _ ready held (fieldsAt (ite_eq_left empty)) last
  · rw [ite_eq_right (by simpa [mark] using empty)]
    rv_block image 56
    rw [arg]
    exact parse _ ready held (fieldsAt (ite_eq_right empty)) last

end BtcLean.Impl.ISA.RV64.GetOp
