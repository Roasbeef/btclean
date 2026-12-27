import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.SizePrefix
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The size of a CompactSize prefix in Core on x86-64

  Core measures a serialization with a stream that only counts. A stream
  object holds the address of the counter at offset 8. `WriteCompactSize`
  adds the length of the prefix of RSI to the counter.

  Checked claims:
  * `leads_prefixSize`: the function adds this length and changes nothing
    else outside its frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (prefixSize)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs counter : Word} {m : Memory} {r : Nat → Word}
  {f : Flags}

set_option hygiene false in
/-- Store the sum and return. -/
local macro "count_back" : tactic => `(tactic|
  (x_run code'
   x_run code'
   x_return
   rw [read_eight]))

set_option maxRecDepth 65536 in
/-- `WriteCompactSize` on a counting stream. -/
theorem leads_prefixSize (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (stream : Shown (reads p) 8 (r 7 + 8#64, 8)) (target : readLE m (r 7 + 8#64) 8 = counter)
    (count : Owned (reads p) (writes p) 8 (counter, 8))
    (gap : Apart (r 4 - 24#64, 32) (counter, 8)) :
    Leads p lib ⟨coreAMD64CompactSizeLengthBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64CompactSizeLengthBase, r, f, m, fs⟩
        [(counter, 8), (r 4 - 24#64, 24)] fun _ heap => readLE heap counter 8 =
          readLE m counter 8 + BitVec.ofNat 64 (prefixSize (r 6).toNat)) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .compactSizeLength
  x_run code' 44 72
  refine leads_branch (fun large => ?_) fun small => ?_
  · x_run code' 44
    refine leads_branch (fun more => ?_) fun less => ?_
    · count_back
      have size : prefixSize (r 6).toNat = if (r 6).toNat < 2 ^ 32 then 5 else 9 := by
        rw [prefixSize, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [size]
      split_ifs <;> first | rfl | omega
    · count_back
      rw [prefixSize, ite_eq_right (by omega), ite_eq_left (by omega)]
  · count_back
    rw [prefixSize, ite_eq_left (by omega)]

end BtcLean.Impl.ISA.X86.Chain
