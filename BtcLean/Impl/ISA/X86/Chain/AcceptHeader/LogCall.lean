import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.LogCall
import BtcLean.Impl.ISA.X86.Chain.Literals
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The calls for the log in `AcceptBlockHeader` of Core on x86-64

  The functions are those of the RV64 proof. `LogPrintf_` has more arguments than registers,
  so the caller pushes the last ones onto the stack. The function finds them above its
  return address.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (StringAt)
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (LogCall Printable)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The linked address. -/
def base : LogCall → Word
  | .log => 0x7d51b0#64
  | .level => 0x7d55b0#64
  | .accept => 0x3ec520#64
  | .download => 0x3f7b00#64
  | .one => 0x3fde70#64
  | .named => 0x3f8730#64
  | .two => 0x400fb0#64
  | .three => 0x3f83c0#64
  | .state => 0x200b30#64
  | .header => 0x190720#64

/-- The names of the function and of the file. -/
def Names (r : Nat → Word) : Prop :=
  r 7 = 17#64 ∧ r 6 = 0xc16ad1#64 ∧ r 2 = 14#64 ∧ r 1 = 0xc167d9#64

/-- The arguments. The log is at `log` and the `ChainstateManager` at `c`. -/
def Arguments (p : Permissions) (H : Heap (UserData p)) (log c : Word) (r : Nat → Word)
    (m : Memory) : LogCall → Prop
  | .log => True
  | .level => r 7 = log ∧ r 6 = 0x200000#64 ∧ r 2 = 1#64
  | .accept => r 7 = 0x200000#64 ∧ r 6 = 1#64
  | .download => r 7 = c
  | .one => Names r ∧ Shown (reads p) 8 (r 4 + 8#64, 24) ∧
      readLE m (r 4 + 16#64) 8 = 0xc36a23#64 ∧
      Printable (user p) H (readLE m (r 4 + 24#64) 8) m
  | .named => Names r ∧ Shown (reads p) 8 (r 4 + 8#64, 32) ∧
      (readLE m (r 4 + 16#64) 8 = 0xc13ab8#64 ∨ readLE m (r 4 + 16#64) 8 = 0xc13c28#64) ∧
      readLE m (r 4 + 24#64) 8 = 0xc16ad1#64 ∧
      Printable (user p) H (readLE m (r 4 + 32#64) 8) m
  | .two => Names r ∧ Shown (reads p) 8 (r 4 + 8#64, 32) ∧
      (readLE m (r 4 + 16#64) 8 = 0xc13b08#64 ∨ readLE m (r 4 + 16#64) 8 = 0xc13b30#64) ∧
      Printable (user p) H (readLE m (r 4 + 24#64) 8) m ∧
      Printable (user p) H (readLE m (r 4 + 32#64) 8) m
  | .three => Names r ∧ (r 9 = 0xc13ad8#64 ∨ r 9 = 0xc13b58#64) ∧
      Shown (reads p) 8 (r 4 + 8#64, 16) ∧ Printable (user p) H (readLE m (r 4 + 8#64) 8) m ∧
      Printable (user p) H (readLE m (r 4 + 16#64) 8) m
  | .state => Shown (reads p) 8 (r 6, 72) ∧ ∃ n k bs cs, n + 1 ≤ 57344 ∧ k + 1 ≤ 57344 ∧
      StringAt (user p) H (r 6 + 8#64) n bs m ∧ StringAt (user p) H (r 6 + 40#64) k cs m
  | .header => (r 6 = coreAMD64IndexTextsBase ∧
        Literals p coreAMD64IndexTextsBase coreAMD64IndexTexts m) ∧
      Printable (user p) H (r 2) m ∧ Shown (reads p) 4 (r 1, 4)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
