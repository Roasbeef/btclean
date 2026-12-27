import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Copied
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Run
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.OriginWrite
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# `GetCoin` copies the code word and gets the answer on x86-64

The answer is true if the amount is not the amount of a spent coin.

Checked claims:

* `giveCode`: the caller's object has the coin of the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinCopied CoinSource Since TempScript Unused changes_copy
  changes_frozen foundWord owned_slice part_slice scriptBlock spentValue taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs value origin x d e : Word}
  {data : List UInt8} {r u : Nat → Word} {f : Flags} {m₀ m heap : Memory}

set_option maxRecDepth 65536 in
/-- The code word and the answer. -/
theorem giveCode (call : GiveCall p H r m)
    (source : CoinSource (user p) H (giveRanges r) x value origin data d m)
    (run : GiveRun p lib H fs value 1 r m₀ m x u heap)
    (script : TempScript (user p) H (r 2 + 8#64) data e heap)
    (fresh : ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b) :
    Leads p lib ⟨coreAMD64CacheGetCoinBase + 218#64, u, f, heap, fs⟩
      (Reached (coreAMD64CacheGetCoinBase + 264#64) fs fun q out =>
        GiveRun p lib H fs value 1 r m₀ m x q out ∧
          ((q 0).setWidth 8).setWidth 64 = foundWord value ∧
          CoinCopied (user p) H m (r 2) value origin data e out) := by
  have next := fun _ : Unit => run
  have start := fun _ : Unit => call
  have setting := run.frame.setting
  have df := run.frame.df
  have u3 := run.frame.u3
  have u5 := run.u5
  have since := run.since
  have amount := run.amount
  have now := source.after since
  have own := now.own
  have code := now.code
  have object := call.object
  have objectTaken := call.objectTaken
  have gap : Apart (r 2, 48) (x, 120) := source.nodeOff _ (.tail _ (.head _))
  have code' := setting.code .cacheGetCoin
  have write : RV64.Span (writes p) (r 2) 48 := object.write
  have read : RV64.Span (reads p) (r 2) 48 := object.read
  have node : RV64.Span (reads p) (x + 112#64) 4 :=
    (owned_slice own (o := 112) (k := 4) (by omega)).read
  have flag : RV64.Span (reads p) (x + 112#64) 1 :=
    (owned_slice own (o := 112) (k := 1) (by omega)).read
  clear run call setting source now
  x_run code' 264
  have word : BitVec.setWidth 64 (BitVec.setWidth 32 (readLE (Btcd.RiscV.storeLE 1 heap
      (r 2 + 40#64) (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
        (BitVec.setWidth 32 (readLE heap (r 2 + 40#64) 1) &&& 4294967294#32 |||
          BitVec.setWidth 32 (readLE heap (x + 112#64) 1) &&& 1#32))))) (r 2 + 40#64) 4) &&&
        1#32 ||| BitVec.setWidth 32 origin &&& 4294967294#32) = origin := by
    rw [← code]
    exact origin_merged _ heap (r 2 + 40#64) (x + 112#64) _ _ rfl
  rw [word]
  have stores : Changes [(r 2 + 40#64, 4)] heap (Btcd.RiscV.storeLE 4 (Btcd.RiscV.storeLE 1 heap
      (r 2 + 40#64) (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
        (BitVec.setWidth 32 (readLE heap (r 2 + 40#64) 1) &&& 4294967294#32 |||
          BitVec.setWidth 32 (readLE heap (x + 112#64) 1) &&& 1#32))))) (r 2 + 40#64) origin) := by
    region
  have copied : readLE (Btcd.RiscV.storeLE 4 (Btcd.RiscV.storeLE 1 heap
      (r 2 + 40#64) (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
        (BitVec.setWidth 32 (readLE heap (r 2 + 40#64) 1) &&& 4294967294#32 |||
          BitVec.setWidth 32 (readLE heap (x + 112#64) 1) &&& 1#32))))) (r 2 + 40#64) origin)
      (r 2 + 40#64) 4 = origin := by
    x_fact
    rw [← code]
    exact readLE_half heap _
  generalize Btcd.RiscV.storeLE 4 (Btcd.RiscV.storeLE 1 heap
      (r 2 + 40#64) (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
        (BitVec.setWidth 32 (readLE heap (r 2 + 40#64) 1) &&& 4294967294#32 |||
          BitVec.setWidth 32 (readLE heap (x + 112#64) 1) &&& 1#32))))) (r 2 + 40#64) origin = mid
    at stores copied ⊢
  have part : Part (r 2 + 40#64, 4) (r 2, 48) := part_slice (o := 40) (by omega)
  have takenH := (next ()).since.owned (start ()).objectTaken
  have step : Since H [] [(r 2 + 40#64, 4)] 0 heap mid :=
    Since.changes stores (by simpa using taken_part takenH part)
  have still : Frozen (user p) heap mid := changes_frozen stores (by simpa using by region)
  have answer (old : Word) : ((blend 8 old (if value = 18446744073709551615#64 then 0#8
      else 1#8)).setWidth 8).setWidth 64 = foundWord value := by
    rw [blend_read_8]
    unfold foundWord spentValue
    split <;> rfl
  have field {a : Word} {n : Nat} (inside : Part (a, n) (r 2, 40)) : Copy heap mid a a n := by
    have gap : Apart (r 2 + 40#64, 4) (r 2, 40) := by
      have := object.read
      region
    exact changes_copy stores (List.forall_mem_singleton.mpr (gap.mono_right inside))
  have out : TempScript (user p) H (r 2 + 8#64) data e mid :=
    script.after (taken_part takenH (part_slice (o := 8) (by omega))) step (by
      have := object.read
      simpa using by region) (fun b mem => by
      simpa using (((fresh b mem).2.apart (start ()).objectTaken).mono_right part).symm)
      fun b mem => (fresh b mem).1
  have run' : GiveRun p lib H fs value 1 r m₀ m x
      (put (put (put u 2 (BitVec.setWidth 64 (BitVec.setWidth 32 origin &&& 4294967294#32))) 1
        value) 0 (blend 8 origin (if value = 18446744073709551615#64 then 0#8 else 1#8)))
      mid := by
    refine (next ()).next (start ()) step still (List.forall_mem_singleton.mpr
      (.inl ⟨_, .tail _ (.head _), by
        have := object.read
        region⟩)) ?_ fun i mem => ?_
    · simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0),
        ite_eq_right (by decide : ¬(48 : Nat) = 1),
        ite_eq_right (by decide : ¬(48 : Nat) = 2)] using df
    · obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by simpa using mem
      all_goals rfl
  exact reached ⟨run', answer origin,
    (read_copied (field (.head (by omega)))).trans (next ()).amount, out, fresh, copied⟩

end BtcLean.Impl.ISA.X86.Chain
