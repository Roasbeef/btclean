import BtcLean.Impl.ISA.X86.ExecuteCloneOutputs

/-!
  # The extent of the copied transaction header

  Checked claims:
  * Both the clear and all eight field writes are confined to the
    same 64 bytes in the caller’s frame.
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


/-- The helper clears its second local, fills the input side with the first table
and installs the second table and the locktime on the output side. -/
def cloneHeaderMem (m : Memory) (sp tx out : Word) : Memory :=
  cloneOutputMem (cloneInputMem (cloneBlankMem m sp) sp tx) sp tx out

private theorem headerStore {heap : Memory} {off v : Word} {width : Nat}
    (fits : (off - 136).toNat + width ≤ 64)
    (prev : Framed m heap (sp + 136) 64) :
    Framed m (storeLE width heap (sp + off) v) (sp + 136) 64 := by
  have eq : sp + 136 + (off - 136) = sp + off := by
    rw [BitVec.add_assoc, BitVec.add_comm (136 : Word), BitVec.sub_add_cancel]
  rw [← eq]
  exact Framed.write fits prev

/-- Clearing the local preserves all bytes outside its 64-byte extent. -/
theorem cloneBlank_frame : Framed m (cloneBlankMem m sp) (sp + 136) 64 := by
  unfold cloneBlankMem clearPair
  iterate 8 apply headerStore (by decide)
  exact fun _ _ _ => rfl

/-- The version and input stores preserve all bytes outside the local. -/
theorem cloneInput_frame {tx : Word} :
    Framed m (cloneInputMem (cloneBlankMem m sp) sp tx) (sp + 136) 64 := by
  unfold cloneInputMem
  dsimp only
  iterate 4 apply headerStore (by decide)
  exact cloneBlank_frame

/-- The final header stores still leave both table counts, the first
table pointer and the original transaction pointer in their saved slots. -/
theorem cloneHeader_frame {tx out : Word} :
    Framed m (cloneHeaderMem m sp tx out) (sp + 136) 64 := by
  unfold cloneHeaderMem cloneOutputMem
  dsimp only
  iterate 4 apply headerStore (by decide)
  exact cloneInput_frame

end BtcLean.Impl.ISA.X86.Execute
