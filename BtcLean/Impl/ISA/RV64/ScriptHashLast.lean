import BtcLean.Impl.ISA.RV64.ScriptHashClosing
import BtcLean.Impl.ISA.RV64.ExecutePushItem
import BtcLean.Impl.ISA.RV64.ExecuteSaved

/-!
  # The engine at the end of the redeem script on RV64

  This record describes the memory after the last script of a pay-to-script-hash
  input. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

/-- Step has ignored the error of DropN at the end of the script with index 2.
The top item of the main stack is `item`, with `d` items below it. -/
structure Last (p : Permissions) (m : Memory) (old vm main ra ptr cap : Word) (d : Nat)
    (item : List UInt8) : Prop where
  /-- The saved return addresses and receivers. -/
  calls : SavedCalls m (base old) vm ra
  /-- The caller's return address is even. -/
  even : ra &&& ~~~1 = ra
  /-- The engine runs the third script. -/
  index : readLE m (vm + 152) 8 = 2
  /-- The engine has three scripts. -/
  size : readLE m (vm + 136) 8 = 3
  /-- No witness program stops the engine. -/
  closing : Closing m vm d
  /-- There is no Taproot context. -/
  tap : readLE m (vm + 424) 8 = 0
  /-- CLEANSTACK is off. -/
  clean : readLE m (vm + 0) 4 &&& 32 = 0
  /-- The slice of the main stack. -/
  header : SliceAt m (vm + 288) main (word (d + 1)) 1003
  /-- The depth is within the limit. -/
  bound : d + 1 ≤ 1000
  /-- The top slot. -/
  top : SliceAt m (StackPush.slot main d) ptr (word item.length) cap
  /-- The item can be read. -/
  read : Span p.readable ptr item.length
  /-- It lies outside the frames of the engine. -/
  frame : DisjointRead (base old) 296 ptr item.length
  /-- It lies outside the engine. -/
  engine : DisjointRead vm 440 ptr item.length
  /-- Its length is a positive Go integer. -/
  small : item.length < 2 ^ 63
  /-- Its bytes. -/
  view : ∀ j (hj : j < item.length), m (ptr + word j) = item[j].toBitVec

end BtcLean.Impl.ISA.RV64.ScriptHash
