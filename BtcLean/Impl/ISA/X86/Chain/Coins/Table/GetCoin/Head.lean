import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Run
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# `GetCoin` copies the amount and loads the script on x86-64

The function stores the amount in the caller's object. It gets the place and the length of the
script of the entry, and it reads the size of the script that the caller's object has.

Checked claims:

* `giveHead`: the function reaches the test of the length with the registers of the copy.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinSource Since changes_copy changes_frozen
  add_sub_cancel_word coinScriptLimit owned_slice part_slice sext_word taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps apart_ne)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs value origin x d : Word}
  {data : List UInt8} {r u : Nat → Word} {f : Flags} {m₀ m : Memory}

set_option maxRecDepth 65536 in
/-- The first part copies the amount and loads the script. -/
theorem giveHead (call : GiveCall p H r m) (frame : GiveFrame p lib H fs r u m₀ m)
    (source : CoinSource (user p) H (giveRanges r) x value origin data d m)
    (empty : readLE m (r 2 + 36#64) 4 = 0#64) (u0 : u 0 = x) (live : x ≠ 0#64) :
    Leads p lib ⟨coreAMD64CacheGetCoinBase + 42#64, u, f, m, fs⟩
      (Reached (coreAMD64CacheGetCoinBase + 346#64) fs fun q out =>
        GiveRun p lib H fs value 0 r m₀ m x q out ∧ q 14 = r 2 + 8#64 ∧ q 12 = d ∧
          q 15 = d + BitVec.ofNat 64 data.length ∧ q 1 = BitVec.ofNat 64 data.length ∧
          q 13 = 0#64 ∧ readLE out (r 2 + 36#64) 4 = 0#64) := by
  obtain ⟨stack, stackTaken, object, objectTaken, apart, -⟩ := call
  obtain ⟨own, taken, amount, script, -, -, few, nodeOff, -⟩ := source
  have gap := nodeOff _ (.tail _ (.head _))
  have size := script.size
  rw [BitVec.add_assoc] at size
  change readLE m (x + 108#64) 4 = _ at size
  have differ : r 2 + 8#64 ≠ x + 80#64 := apart_ne (i := 8) (j := 8)
    ((gap.mono (part_slice (o := 8) (by omega))).mono_right (part_slice (o := 80) (by omega)))
    (by decide) (by decide)
  have place := script.place
  clear script
  have setting := frame.setting
  have df := frame.df
  have u3 := frame.u3
  have few' : data.length ≤ 10000 := few
  have code' := setting.code .cacheGetCoin
  have own' := own.toShown
  have obj := object.toShown
  have low : Part (r 2, 8) (r 2, 48) := .head (by omega)
  have write : RV64.Span (writes p) (r 2) 48 := object.write
  have n72 : RV64.Span (reads p) (x + 72#64) 8 :=
    (owned_slice own (o := 72) (k := 8) (by omega)).read
  have n80 : RV64.Span (reads p) (x + 80#64) 8 :=
    (owned_slice own (o := 80) (k := 8) (by omega)).read
  have n108 : RV64.Span (reads p) (x + 108#64) 4 :=
    (owned_slice own (o := 108) (k := 4) (by omega)).read
  x_run code' 110
  rw [ite_eq_right live]
  x_run code' 110
  rw [ite_eq_right differ]
  x_run code' 110
  have word : ∀ n : Nat, n < 2 ^ 31 →
      ((BitVec.ofNat 64 n).setWidth 32).toNat = n := fun n lt => by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have changes : Changes [(r 2, 8)] m (Btcd.RiscV.storeLE 8 m (r 2) value) := by region
  have still : Frozen (user p) m (Btcd.RiscV.storeLE 8 m (r 2) value) :=
    changes_frozen changes (by simpa using by region)
  have since : Since H [] (giveRanges r) 0 m (Btcd.RiscV.storeLE 8 m (r 2) value) :=
    (Since.changes (H := H) changes (by simpa using taken_part objectTaken low)).parts
      (by simpa using .inr low)
  have stored : readLE (Btcd.RiscV.storeLE 8 m (r 2) value) (r 2) 8 = value := by x_fact
  have unset : readLE (Btcd.RiscV.storeLE 8 m (r 2) value) (r 2 + 36#64) 4 = 0#64 := by
    rw [← empty]
    x_fact
  have held : Copy m (Btcd.RiscV.storeLE 8 m (r 2) value) (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy changes (by
      have part : Part (r 4 - 64#64, 72) (r 4 - 4200#64, 4208) := by region
      simpa using ((apart.mono part).mono_right low).symm)
  have finish (q : Nat → Word) (out : Forward q) (q3 : q 3 = u 3) (q4 : q 4 = u 4) (q5 : q 5 = x) :
      GiveRun p lib H fs value 0 r m₀ m x q (Btcd.RiscV.storeLE 8 m (r 2) value) :=
    ⟨frame.after still held out q4 q3, q5, since, still, stored⟩
  have length (z : Word) :
      BitVec.ofNat 64 data.length + z - z = BitVec.ofNat 64 data.length := by
    rw [BitVec.add_comm, add_sub_cancel_word]
  clear frame
  by_cases short : data.length ≤ 28
  · have at_ : d = x + 80#64 := (place.resolve_right fun h => absurd h.1 (by omega)).2
    rw [ite_eq_left short, word _ (by omega), ite_eq_left short]
    x_run code' 346
    x_run code' 346
    have narrow : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 data.length)) =
        BitVec.ofNat 64 data.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, word _ (by omega), BitVec.toNat_ofNat]
    rw [narrow, length, BitVec.add_comm (BitVec.ofNat 64 data.length), at_]
    exact reached ⟨finish _ (by x_fact) (by x_fact) (by x_fact) (by x_fact), by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact, unset⟩
  · have long : 28 < data.length := by omega
    have ptr : readLE m (x + 80#64) 8 = d := (place.resolve_left fun h => absurd h.1 short).2.1
    rw [ite_eq_right short, word _ (by omega),
      ite_eq_right (show ¬data.length + 29 ≤ 28 by omega)]
    x_run code' 346
    x_run code' 346
    have narrow : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (data.length + 29)) -
        29#32) = BitVec.ofNat 64 data.length := by
      rw [BitVec.ofNat_add, BitVec.setWidth_add _ _ (by decide)]
      change BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 data.length) + 29#32 -
        29#32) = _
      rw [BitVec.add_sub_cancel]
      exact sext_word (by omega)
    rw [narrow, length, BitVec.add_comm (BitVec.ofNat 64 data.length)]
    exact reached ⟨finish _ (by x_fact) (by x_fact) (by x_fact) (by x_fact), by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact, unset⟩

end BtcLean.Impl.ISA.X86.Chain
