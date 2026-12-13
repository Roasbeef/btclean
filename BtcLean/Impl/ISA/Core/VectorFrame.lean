import BtcLean.Impl.ISA.Core.Space

/-!
  # The reader's full frame with a separate vector

  The prologue writes the caller saves and guard above the scratch area.
  The reader body can update the vector header and its allocation as well
  as the cursor, opcode and scratch bytes. Neither vector region may
  overlap a saved word.

  Checked claims:
  * The prologue preserves the vector header.
  * With separate outputs, the body leaves the saved words intact.
  * The two stages together preserve reads outside the entire frame
    and all output regions.
-/

namespace BtcLean.Impl.ISA.Core.Output

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

/-- A caller location lies outside the full stack, both references,
the vector header and its allocation. -/
def Outside (w : Area) (size : Nat) (vec buf : Word) (cap : Nat) (a : Word) (n : Nat) : Prop :=
  w.Clear size a n ∧ DisjointRead vec 24 a n ∧ DisjointRead buf cap a n

/-- Every disjoint caller read retains its entry value. -/
def Preserved (w : Area) (size : Nat) (vec buf : Word) (cap : Nat) (m out : Memory) : Prop :=
  ∀ a n, Outside w size vec buf cap a n → readLE out a n = readLE m a n

variable {w : Area} {m saved out : Memory} {base p stop vec buf finish limit off : Word}
  {size cap : Nat} {bytes : List UInt8} {code : Array (BitVec 8)}

/-- The caller saves preserve all three pointers of the vector. -/
theorem Space.savedHeader (space : Space w size vec buf cap base code p bytes)
    (frame : Framed m saved w.sp size) (header : Header m vec buf finish limit) :
    Header saved vec buf finish limit :=
  header.after fun i hi => frame _ _ (space.header.1.field i 8 hi)

/-- The parser and vector writes leave the guard and caller saves intact. -/
theorem Space.slot (space : Space w size vec buf cap base code p bytes)
    (entry : w.Entry size base code m p stop bytes)
    (keep : Frame w saved out vec buf cap) (above : 24 ≤ off.toNat) (fits : off.toNat + 8 ≤ size) :
    readLE out (w.sp + off) 8 = readLE saved (w.sp + off) 8 := by
  have hdr := space.header.1.flip.field off.toNat 8 fits
  have bufSafe := space.storage.1.flip.field off.toNat 8 fits
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at hdr bufSafe
  exact keep _ _ (entry.above above fits) hdr bufSafe

/-- Saving the caller followed by all reader stores preserves disjoint reads. -/
theorem Space.preserved (space : Space w size vec buf cap base code p bytes)
    (frame : Framed m saved w.sp size) (keep : Frame w saved out vec buf cap) :
    Preserved w size vec buf cap m out :=
  fun a n h => (keep _ _ (h.1.away space.room) h.2.1 h.2.2).trans (frame a n h.1.1)

end BtcLean.Impl.ISA.Core.Output
