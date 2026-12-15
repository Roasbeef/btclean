import BtcLean.Impl.ISA.X86.ExecuteCloneBuild

/-!
  # Reading the eight fields of the copied transaction header

  Checked claims:
  * The four-byte scalars agree with the source, and each slice
    has the measured pointer and count in the reached local.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}


open BtcLean.Impl.Btcd.RiscV (readLE_store32 readLE_store64)

/-- The local keeps the original version and locktime. Both capacities
equal the saved counts, and both tables use the supplied pointer words. -/
def CloneFields (m localMem : Memory) (sp tx out : Word) : Prop :=
  (readLE localMem (sp + 136) 4).truncate 32 = (readLE m tx 4).truncate 32 ∧
  readLE localMem (sp + 144) 8 = readLE m (sp + 224) 8 ∧
  readLE localMem (sp + 152) 8 = readLE m (sp + 64) 8 ∧
  readLE localMem (sp + 160) 8 = readLE m (sp + 64) 8 ∧
  readLE localMem (sp + 168) 8 = out ∧
  readLE localMem (sp + 176) 8 = readLE m (sp + 56) 8 ∧
  readLE localMem (sp + 184) 8 = readLE m (sp + 56) 8 ∧
  (readLE localMem (sp + 192) 4).truncate 32 = (readLE m (tx + 56) 4).truncate 32

/-- Reading the completed local returns each of the eight source fields. -/
theorem cloneFields {tx out : Word} (gap : DisjointRead sp 256 tx 64) :
    CloneFields m (cloneHeaderMem m sp tx out) sp tx out := by
  have source : DisjointRead (sp + 136) 64 tx 64 := gap.storeField 136 64 (by decide)
  have scalar : DisjointRead (sp + 136) 64 tx 4 := by
    simpa using source.field 0 4 (by decide)
  have lock : DisjointRead (sp + 136) 64 (tx + 56) 4 := source.field 56 4 (by decide)
  have txIn := cloneInput_frame (m := m) (sp := sp) (tx := tx)
  have blank := cloneBlank_frame (m := m) (sp := sp)
  unfold CloneFields cloneHeaderMem cloneOutputMem
  simp only [txIn _ _ lock,
    txIn _ _ (show DisjointRead (sp + 136) 64 (sp + 56) 8 from
      DisjointRead.atOffsets sp (by decide))]
  simp (disch := decide) only [cloneInputMem, DisjointRead.read_field, readLE_store64,
    readLE_store32, blank _ _ scalar,
    blank _ _ (show DisjointRead (sp + 136) 64 (sp + 224) 8 from
      DisjointRead.atOffsets sp (by decide)),
    blank _ _ (show DisjointRead (sp + 136) 64 (sp + 64) 8 from
      DisjointRead.atOffsets sp (by decide))]
  simp

end BtcLean.Impl.ISA.X86.Execute
