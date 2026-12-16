import BtcLean.Impl.ISA.RV64.ExecuteSerializerReceive

/-!
  # The serialized transaction frame on the first receive

  Checked claims:
  * The measured frame retains all spilled words at their actual widths.
  * The caller link survives between the local and argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- Exactly the encoder prologue and the empty destination writes
precede the receive call. -/
def serializerHeap (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  emptyElement (serializerSaved m sp r) sp

/-- The prologue and receiver initialization span the same 200 bytes. -/
theorem serializerHeap_frame : Scan.Framed m (serializerHeap m sp r) sp 200 := by
  unfold serializerHeap emptyElement
  iterate 3 apply Scan.Framed.write (by decide)
  exact serializerSaved_frame

/-- All three words of the destination slice are zero. -/
theorem emptyElement_fields (m : Memory) (sp : Word) :
    let heap := emptyElement m sp
    readLE heap (sp + 128) 8 = 0 ∧ readLE heap (sp + 136) 8 = 0 ∧
    readLE heap (sp + 144) 8 = 0 := by
  dsimp only [emptyElement]
  simp (disch := decide) only [DisjointRead.read_field, readLE_store64, and_self]

/-- The serializer's local control and result fields start at zero.
Its own link, the earlier link and all five arguments remain exact. -/
theorem serializerHeap_fields (m : Memory) (sp : Word) (r : Nat → Word) :
    let heap := serializerHeap m sp r
    readLE heap (sp + 0) 8 = r 1 ∧
    readLE heap (sp + 71) 1 = 0 ∧ readLE heap (sp + 72) 8 = 0 ∧
    readLE heap (sp + 80) 8 = 0 ∧ readLE heap (sp + 152) 8 = 0 ∧
    readLE heap (sp + 160) 8 = readLE m (sp + 160) 8 ∧
    readLE heap (sp + 168) 8 = r 10 ∧ readLE heap (sp + 176) 8 = r 11 ∧
    readLE heap (sp + 184) 8 = r 12 ∧
    (readLE heap (sp + 192) 4).truncate 32 = (r 13).truncate 32 ∧
    (readLE heap (sp + 196) 4).truncate 32 = (r 14).truncate 32 := by
  dsimp only [serializerHeap, emptyElement, serializerSaved]
  simp (disch := decide) only [DisjointRead.read_field, readLE_store64, readLE_store32,
    and_self, true_and, and_true]
  simp [readByte, storeLE]

end BtcLean.Impl.ISA.RV64.Execute
