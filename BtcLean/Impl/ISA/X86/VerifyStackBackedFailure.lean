import BtcLean.Impl.ISA.X86.VerifyStackBackedReturn

/-!
  # Destroying the x86-64 main stack after an interpreter error

  An error can leave every operand on the stack. The destructor then
  starts from the represented items with no extra slot above them.

  Checked claims:
  * The represented items supply the destructor inputs.
  * The routed status keeps the array limit, headers and payloads.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory} {sp array code : Word}
  {capacity : Nat} {live : Word → Prop} {items : Items}

/-- The represented items alone give the destructor its inputs. -/
theorem remainingItems
    (storage : Eval.Payload.Initial.Entries p live m array capacity items)
    (room : items.length ≤ capacity) (spills : Span live (sp + 1864#64) 104) :
    Remaining p (withRegion live array (24 * capacity)) sp m array items := by
  obtain ⟨data, owned, slots⟩ := storage
  have fit := slots.2.2.2.1
  have less : 24 * items.length ≤ 24 * capacity := Nat.mul_le_mul_left 24 room
  have area := regionSpan live fit.le
  have within : 0 + 24 * items.length ≤ 24 * capacity := by rwa [Nat.zero_add]
  refine ⟨owned.extended slots, slotsOf data, by omega, ?_, ?_, ?_⟩
  · have run := slots.1.2.1.field 0 _ within
    rwa [BitVec.add_zero] at run
  · have run := area.field 0 _ within
    rwa [BitVec.add_zero] at run
  have run := ((slots.apart (prior _ spills)).flip).field 0 _ within
  rwa [BitVec.add_zero] at run

/-- The status store and saved-stack cleanup retain the represented
items and their array limit. -/
theorem Routed.beforeItems
    (h : Routed m out sp (r 9) code)
    (slot : Status p sp (r 9)) (keep : r 9 ≠ 0 → Span live (r 9) 4)
    (frame : Span live sp 2632)
    (limit : readLE m (sp + 2000#64) 8 = array + word (24 * capacity))
    (storage : Eval.Payload.Initial.Entries p live m array capacity items)
    (room : items.length ≤ capacity) :
    readLE out (sp + 2000#64) 8 = array + word (24 * capacity) ∧
      Eval.Payload.Initial.Entries p live out array capacity items := by
  obtain ⟨data, owned, slots⟩ := storage
  have same (i k : Nat) (fit : i + k ≤ 24 * capacity) :
      readLE out (array + word i) k = readLE m (array + word i) k :=
    h.preserved _ _ ⟨(slots.apart (prior _ frame)).flip.field i k fit,
      fun nz => (slots.apart (prior _ (keep nz))).flip.field i k fit⟩
  refine ⟨?_, data.after (headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · obtain ⟨_, _, cap, spill⟩ := h
    have gap : DisjointRead sp 1968 (sp + 2000#64) 8 := by
      simpa using DisjointRead.atOffsets sp (dst := 0) (src := 2000)
        (width := 1968) (count := 8) (by decide)
    rw [spill _ _ gap, report_read slot _ _ _ _ (by decide), cap, limit]
  · intro i k fit
    exact same _ _ (by omega)
  intro a k _ gap
  exact h.preserved _ _ ⟨gap _ _ frame, fun nz => gap _ _ (keep nz)⟩

end BtcLean.Impl.ISA.X86.Verify
