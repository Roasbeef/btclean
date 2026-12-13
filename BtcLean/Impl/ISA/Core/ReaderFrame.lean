import BtcLean.Impl.ISA.Core.Area
import BtcLean.Impl.ISA.Initial
import BtcLean.Impl.ISA.Frame

/-!
  # The full stack frame of Core's opcode reader

  The prologue saves the caller above the scratch bytes. The body
  writes the scratch area and two output references. The epilogue
  must recover every saved word before it returns.

  Checked claims:
  * Stores to the frame establish the body layout without changing
    the input iterator or any script bytes.
  * The body preserves every saved word above its scratch area.
  * Composing both sets of writes preserves reads outside the full
    frame and the two output references.
-/

namespace BtcLean.Impl.ISA.Core.Area

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

/-- The range is outside the entire frame and both output references. -/
def Clear (w : Area) (size : Nat) (addr : Word) (width : Nat) : Prop :=
  DisjointRead w.sp size addr width ∧ Apart w.iter addr width ∧ DisjointRead w.dst 4 addr width

/-- All reads outside the complete writable area retain their entry values. -/
def Preserved (w : Area) (size : Nat) (m out : Memory) : Prop :=
  ∀ addr width, w.Clear size addr width → readLE out addr width = readLE m addr width

/-- The caller supplies two distinct outputs outside the frame and
a readable script suffix. Code and script lie outside all three writes. -/
def Entry (w : Area) (size : Nat) (base : Word) (code : Array (BitVec 8))
    (m : Memory) (p stop : Word) (bytes : List UInt8) : Prop :=
  DisjointRead w.sp size w.iter 8 ∧ DisjointRead w.sp size w.dst 4 ∧
    Apart w.iter w.dst 4 ∧ w.Clear size base code.size ∧ Text.Mapped base code m ∧
    w.Clear size p bytes.length ∧ ScriptRange m p stop bytes ∧ readLE m w.iter 8 = p

variable {w : Area} {size n : Nat} {base p stop addr off : Word} {code : Array (BitVec 8)}
  {m saved out : Memory} {bytes : List UInt8}

private theorem scratch (room : 24 ≤ size) (sep : DisjointRead w.sp size addr n) :
    DisjointRead w.sp 24 addr n :=
  fun i hi => le_trans room (sep i hi)

/-- Any read clear of the whole frame also avoids the scratch area. -/
theorem Clear.away (safe : w.Clear size addr n) (room : 24 ≤ size) : w.Away addr n :=
  ⟨scratch room safe.1, safe.2⟩

/-- The prologue's stores leave a valid body layout and input cursor. -/
theorem Entry.layout (entry : w.Entry size base code m p stop bytes)
    (room : 24 ≤ size) (frame : Framed m saved w.sp size) :
    w.Layout base code saved p stop bytes ∧ readLE saved w.iter 8 = p := by
  obtain ⟨it, dst, sep, text, image, data, view, cursor⟩ := entry
  exact ⟨⟨⟨scratch room it, scratch room dst, sep⟩, text.away room,
    frame.mapped text.1 image, data.away room, view.after (fun _ => frame.byte data.1)⟩,
    (frame _ _ it).trans cursor⟩

/-- Every saved word above the scratch area avoids all three parser writes. -/
theorem Entry.above (entry : w.Entry size base code m p stop bytes)
    (above : 24 ≤ off.toNat) (fits : off.toNat + 8 ≤ size) :
    w.Away (w.sp + off) 8 := by
  have it := entry.1.flip.field off.toNat 8 fits
  have dst := entry.2.1.flip.field off.toNat 8 fits
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at it dst
  refine ⟨?_, it, dst⟩
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm w.sp, BitVec.add_sub_cancel]
  have hi' : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have limit : size ≤ 2 ^ 64 := by
    have d := entry.1 0 (by decide)
    have bound := (w.iter + BitVec.ofNat 64 0 - w.sp).isLt
    omega
  rw [BitVec.toNat_add, hi', Nat.mod_eq_of_lt (by omega)]
  omega

/-- The body leaves each saved word above the scratch region intact. -/
theorem Entry.slot (entry : w.Entry size base code m p stop bytes)
    (keep : w.Kept saved out) (above : 24 ≤ off.toNat) (fits : off.toNat + 8 ≤ size) :
    readLE out (w.sp + off) 8 = readLE saved (w.sp + off) 8 :=
  keep _ _ (entry.above above fits)

/-- Together the prologue and body preserve all reads outside the frame
and the caller's iterator and opcode fields. -/
theorem Kept.preserved (keep : w.Kept saved out) (room : 24 ≤ size)
    (frame : Framed m saved w.sp size) : w.Preserved size m out :=
  fun a n safe => (keep a n (safe.away room)).trans (frame a n safe.1)

end BtcLean.Impl.ISA.Core.Area
