import BtcLean.Impl.ISA.X86.FrameRequest
import BtcLean.Impl.ISA.X86.WitnessProgramCopyCode
import BtcLean.Impl.ISA.X86.WitnessProgramStart

/-!
  # The record `CopySite`

  The registers before the bytes are copied to `q`.

  Checked claims: none. The module only states the type for `WitnessProgramCopy`.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs src q a : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {code : List UInt8}

/-- The variables during the copy. The script object is still empty. -/
def ProgramCall.empty (C : ProgramCall) : List (Word × Nat × Word) :=
  (140#64, 4, 0) :: C.building

/-- They lie above the stack of the storage calls. -/
private theorem empty_clear : Clearance programShape C.empty := by
  simp only [Clearance, ProgramCall.empty, ProgramCall.building, ProgramCall.cells, cellSlots,
    List.map_cons, List.map_nil]
  decide

/-- The object for the copy has slots of its own. -/
private theorem temp_apart : ∀ o ∈ [((32#64 : Word), 8), (144#64, 32), (172#64, 4), (144#64, 28)],
    ∀ z ∈ cellSlots C.empty, SlotsApart o z := by
  simp only [ProgramCall.empty, ProgramCall.building, ProgramCall.cells, cellSlots,
    List.map_cons, List.map_nil]
  decide

/-- The registers before the bytes are copied to `q`. -/
structure CopySite (C : ProgramCall) (fs src q a : Word) (n cap l : Nat) (u : State) : Prop where
  /-- The registers of the body. -/
  site : ProgramSite C fs (programEntry + 684) u
  /-- The number of witness items. -/
  count : u.regs 12 = word n
  /-- The status pointer. -/
  status : u.regs 13 = C.err
  /-- The witness items. -/
  items : u.regs 14 = src
  /-- The place of the copy. -/
  into : u.regs 0 = q
  /-- The size field of the copy. -/
  field : u.regs 1 = word (sizeField cap l)
  /-- The start of the bytes. -/
  from_ : u.regs 15 = a
  /-- Their end. -/
  stop : u.regs 3 = a + word l
  /-- A short copy is inline. A longer one has a block. -/
  form : (l ≤ 28 ∧ q = C.sp + 144#64 ∧ cap = 0) ∨ (28 < cap ∧ cap = l ∧
    readLE u.mem (C.sp + 144#64) 8 = q ∧ readLE u.mem (C.sp + 152#64) 4 = word cap)

end BtcLean.Impl.ISA.X86.Witness
