import BtcLean.Impl.ISA.UnwindBytes
import BtcLean.Impl.ISA.UnwindLanding

/-!
  # The exception table of a function

  This is the table of GCC in `.gcc_except_table`. It says for each call
  where control continues if the call throws.
-/

namespace BtcLean.Impl.ISA.Unwind

/-- The record for the calls between two offsets of a function. -/
structure CallSite where
  /-- The offset of the first instruction. -/
  start : Nat
  /-- The number of bytes. -/
  size : Nat
  /-- The offset of the code that takes over, or zero. -/
  pad : Nat
  /-- The position of the first action, counted from one, or zero. -/
  action : Nat

/-- The records in `bytes`, of which there are at most `n`. -/
def callSites (form : Nat) : Nat → Bytes → Option (List CallSite)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, bytes => do
    let (start, bytes) ← field form bytes
    let (size, bytes) ← field form bytes
    let (pad, bytes) ← field form bytes
    let (action, bytes) ← uleb bytes
    return ⟨start, size, pad, action⟩ :: (← callSites form n bytes)

/-- What the exception table `table` says about the call at `offset`. The
only action read is a last one with the filter 1, and its type must be the
null pointer, which stands for `catch (...)`. A call without a record ends
the program, so it has no landing. -/
def landing (table : Bytes) (offset : Nat) : Option Landing := do
  let base :: types :: bytes := table | none
  if base ≠ 0xff then none
  let bytes ← if types = 0xff then some bytes else
    (uleb bytes).bind fun r => if r.1 = r.2.length then some r.2 else none
  let form :: bytes := bytes | none
  let (size, bytes) ← uleb bytes
  let site ← (← callSites form.toNat size (bytes.take size)).find? fun s =>
    decide (s.start ≤ offset ∧ offset < s.start + s.size)
  if site.pad = 0 then some .up
  else if site.action = 0 then some (.cleanup site.pad)
  else if ((bytes.drop size).drop (site.action - 1)).take 2 = [1, 0] ∧
      types ≠ 0xff ∧ bytes.drop (bytes.length - 4) = [0, 0, 0, 0] then some (.all site.pad)
  else none

end BtcLean.Impl.ISA.Unwind
