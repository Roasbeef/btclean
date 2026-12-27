import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TempPlace
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Run
import BtcLean.Impl.ISA.X86.Chain.MallocCalls
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# `GetCoin` gets the place for the script on x86-64

The script object of the caller is empty. A short script has its place in the object. For a longer
script, the function gets a new block from `malloc`.

Checked claims:

* `givePlace`: the function reaches the store of the size with the place.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since TempPlace changes_copy changes_frozen coinScriptLimit
  owned_slice part_slice sext_word taken_part unused_grant)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs value x d : Word}
  {data : List UInt8} {r u : Nat → Word} {f : Flags} {m₀ m heap : Memory}

set_option maxRecDepth 65536 in
/-- The place for the bytes. -/
theorem givePlace (call : GiveCall p H r m) (few : data.length ≤ coinScriptLimit)
    (run : GiveRun p lib H fs value 0 r m₀ m x u heap) (u14 : u 14 = r 2 + 8#64) (u12 : u 12 = d)
    (u15 : u 15 = d + BitVec.ofNat 64 data.length) (u1 : u 1 = BitVec.ofNat 64 data.length)
    (u13 : u 13 = 0#64) (empty : readLE heap (r 2 + 36#64) 4 = 0#64) :
    Leads p lib ⟨coreAMD64CacheGetCoinBase + 346#64, u, f, heap, fs⟩
      (Reached (coreAMD64CacheGetCoinBase + 167#64) fs fun q out =>
        GiveRun p lib H fs value 1 r m₀ m x q out ∧ q 14 = r 2 + 8#64 ∧ q 12 = d ∧
          q 15 = d + BitVec.ofNat 64 data.length ∧ q 1 = BitVec.ofNat 64 data.length ∧
          q 13 = (if data.length ≤ 28 then 0#64 else 29#64) ∧
          ∃ e, TempPlace (user p) H (r 2, 48) m (r 2 + 8#64) data.length e out) := by
  have next := fun _ : Unit => run
  have start := fun _ : Unit => call
  have setting := run.frame.setting
  have df := run.frame.df
  have u3 := run.frame.u3
  have u4 := run.frame.u4
  have since := run.since
  have heaps := run.frame.setting.heaps
  have keep := run.frame.setting.host.keep
  obtain ⟨stack, stackTaken, object, objectTaken, apart, room⟩ := call
  have few' : data.length ≤ 10000 := few
  have word : ((BitVec.ofNat 64 data.length).setWidth 32).toNat = data.length := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have narrow : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 data.length)) =
      BitVec.ofNat 64 data.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, word, BitVec.toNat_ofNat]
  have signed : (BitVec.ofNat 64 data.length).toInt = data.length := by
    have small : (BitVec.ofNat 64 data.length).toNat = data.length := by
      rw [BitVec.toNat_ofNat]
      omega
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [small]; omega), small]
  have code' := setting.code .cacheGetCoin
  clear run setting
  x_run code' 167
  rw [word]
  have inside : Part (r 2 + 8#64, 32) (r 2, 48) := part_slice (o := 8) (by omega)
  by_cases short : data.length ≤ 28
  · rw [ite_eq_left short]
    x_run code' 167
    have run : GiveRun p lib H fs value 1 r m₀ m x
        (put (put u 13 0#64) 7 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.ofNat 64 data.length)))) heap :=
      (next ()).next (T := []) (k := 1) (start ()) (Since.refl.less (by omega)) .refl (by simp)
        (by simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 13),
          ite_eq_right (by decide : ¬(48 : Nat) = 7)] using df) (by
          intro i mem
          obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by simpa using mem
          all_goals rfl)
    have part := owned_slice object (o := 8) (k := 32) (by omega)
    have inline : Owned (reads p) (writes p) 8 (r 2 + 8#64, 32) := by
      have aligned := object.aligned
      refine ⟨⟨?_, part.read⟩, part.write⟩
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at aligned ⊢
      omega
    rw [ite_eq_left short]
    exact reached ⟨run, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, _,
      .inline inline short inside objectTaken⟩
  · rw [ite_eq_right short, narrow]
    have long : 28 < data.length := by omega
    x_run code' 167
    rw [ite_eq_right (show ¬(BitVec.ofNat 64 data.length).toInt ≤ 28 by rw [signed]; omega)]
    x_run code' 167
    have pushed : Changes [(r 4 - 96#64, 16)] heap (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap
        (r 4 + 18446744073709551528#64) (BitVec.ofNat 64 data.length))
        (r 4 + 18446744073709551520#64) 6951768#64) := by region
    generalize eq : Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap
      (r 4 + 18446744073709551528#64) (BitVec.ofNat 64 data.length))
      (r 4 + 18446744073709551520#64) 6951768#64 = mid at pushed ⊢
    have spill : readLE mid (r 4 - 88#64) 8 = BitVec.ofNat 64 data.length := by
      rw [← eq]
      x_fact
    have ret : readLE mid (r 4 - 96#64) 8 = 6951768#64 := by
      rw [← eq]
      x_fact
    clear eq
    rw [show r 4 + 18446744073709551520#64 = r 4 - 96#64 by bv_omega]
    have here : H.Owned heap (r 4 - 4200#64) 4208 := since.owned stackTaken
    have step : Since H [] [(r 4 - 96#64, 16)] 0 heap mid :=
      Since.changes pushed (by simpa using taken_part here (by region))
    have pos : 0 < data.length := by omega
    have small : data.length ≤ largeLimit := few'.trans (by decide)
    have costs : units data.length = 1 := by
      unfold units
      omega
    have room' : ∃ j, H.room mid (j + units data.length) := by
      obtain ⟨j, room⟩ := room
      exact ⟨j, costs ▸ step.room _ (since.room _ room)⟩
    have link : Canonical (readLE mid (r 4 - 96#64) 8) := by
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    x_heap (leads_malloc (H := H) (n := data.length) heaps) with q out same keeps grant
    rw [show r 4 + 18446744073709547424#64 = r 4 - 4192#64 by bv_omega] at grant
    have q4 : q 4 = r 4 - 88#64 := by
      rw [‹q 4 = r 4 + 18446744073709551528#64›]
      bv_omega
    obtain ⟨g, q0⟩ : ∃ g, q 0 = g := ⟨_, rfl⟩
    rw [q0] at grant
    have live : g ≠ 0#64 := grant.nonzero
    have grown := Since.grant grant
    have spill' : readLE out (r 4 - 88#64) 8 = BitVec.ofNat 64 data.length := by
      have part : Part (r 4 - 88#64, 8) (r 4 - 4200#64, 4208) := by region
      have copy := grown.copy (step.owned (taken_part here part)) (by simpa using by region)
      exact (read_copied copy).trans spill
    have saves (i : Nat) (mem : i ∈ saved) := ‹Keeps saved q _› i mem
    have q3 : q 3 = r 2 := (saves 3 (by decide)).trans (by simp only [↓readPut]; try exact u3)
    have q5 : q 5 = x :=
      (saves 5 (by decide)).trans (by simp only [↓readPut]; try exact (next ()).u5)
    have q12 : q 12 = d := (saves 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
    have q13 : q 13 = 0#64 := (saves 13 (by decide)).trans (by simp only [↓readPut]; try exact u13)
    have q14 : q 14 = r 2 + 8#64 :=
      (saves 14 (by decide)).trans (by simp only [↓readPut]; try exact u14)
    have q15 : q 15 = d + BitVec.ofNat 64 data.length :=
      (saves 15 (by decide)).trans (by simp only [↓readPut]; try exact u15)
    have low : Part (r 2 + 8#64, 40) (r 2, 48) := part_slice (o := 8) (by omega)
    have ownO : H.Owned out (r 2 + 8#64) 40 :=
      grown.owned (step.owned (since.owned (taken_part objectTaken low)))
    have write : RV64.Span (writes p) (r 2) 48 := object.write
    have still : Frozen (user p) heap out :=
      (changes_frozen (p := user p) pushed (by simpa using by region)).trans same
    have code' := ((next ()).frame.setting.frozen still).code .cacheGetCoin
    have stackR : RV64.Span (reads p) (r 4 - 88#64) 8 := by
      have := stack.read
      region
    x_run code' 167
    rw [ite_eq_right live]
    x_run code' 167
    x_run code' 167
    x_run code' 167
    x_run code' 167
    rw [narrow]
    have stores : Changes [(r 2 + 8#64, 12)] out (Btcd.RiscV.storeLE 4
        (Btcd.RiscV.storeLE 8 out (r 2 + 8#64) g) (r 2 + 16#64) (BitVec.ofNat 64 data.length)) := by
      region
    have ptr : readLE (Btcd.RiscV.storeLE 4 (Btcd.RiscV.storeLE 8 out (r 2 + 8#64) g)
        (r 2 + 16#64) (BitVec.ofNat 64 data.length)) (r 2 + 8#64) 8 = g := by x_fact
    generalize Btcd.RiscV.storeLE 4 (Btcd.RiscV.storeLE 8 out (r 2 + 8#64) g)
      (r 2 + 16#64) (BitVec.ofNat 64 data.length) = fin at stores ptr ⊢
    have part : Part (r 2 + 8#64, 12) (r 2 + 8#64, 40) := .head (by omega)
    have more : Since H [] [(r 2 + 8#64, 12)] 0 out fin :=
      Since.changes stores (by simpa using taken_part ownO part)
    rw [costs] at grown
    have all : Since H [] [(r 4 - 4192#64, 4112), (r 2 + 8#64, 40)] 1 heap fin :=
      ((step.parts (T := [(r 4 - 4192#64, 4112), (r 2 + 8#64, 40)]) (by
          simpa using .inl (by region))).trans grown (by simp) (by
            simpa using .inl (.inl (by region)))).trans more (by simp) (by
              simpa using .inl (.inr part))
    have still' : Frozen (user p) heap fin :=
      still.trans (changes_frozen stores (by simpa using by region))
    have run : GiveRun p lib H fs value 1 r m₀ m x
        (put (put q 13 29#64) 1 (BitVec.ofNat 64 data.length)) fin := by
      refine (next ()).next (start ()) all still'
        (fun q mem => .inl ⟨q, mem, .refl⟩) ?_ fun i mem => ?_
      · simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 13),
          ite_eq_right (by decide : ¬(48 : Nat) = 1)] using ‹Forward q›
      · obtain rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 := by simpa using mem
        · exact q3.trans ((next ()).frame.u3).symm
        · exact q4.trans ((next ()).frame.u4).symm
        · exact q5.trans ((next ()).u5).symm
    rw [ite_eq_right short]
    exact reached ⟨run, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, g,
      .block grant (since.trans step (by simp) (by simpa using .inl (.inl (by region)))) long inside
        objectTaken more ptr⟩
end BtcLean.Impl.ISA.X86.Chain
