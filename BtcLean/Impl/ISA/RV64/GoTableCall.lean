import BtcLean.Impl.ISA.RV64.GoTableElement

/-!
  # The entry of a Go allocation of tables or records

  shallowCopyTx calls the same Go routine as the byte buffers, with other
  element types and a length equal to the capacity. opcodeCheckMultiSig starts
  its tables with the length zero. The routine allocates the capacity.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of an allocation of n elements. -/
structure TableCall (p : Permissions) (e : Element) (n : Nat) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64MakeSliceBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The element type is linked. -/
  known : e ∈ elements
  /-- The argument is its descriptor. -/
  type : s.regs 10 = e.base ∧ Mapped e.base e.image s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable e.base e.image.size
  /-- The capacity is `n`, and the length is at most the capacity. -/
  size : (∃ l ≤ n, s.regs 11 = word l) ∧ s.regs 12 = word n ∧ n < 2 ^ 63

end BtcLean.Impl.ISA.RV64
