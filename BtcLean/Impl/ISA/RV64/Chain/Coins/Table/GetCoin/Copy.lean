import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Call
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Frame
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Text
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkSpace
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.TempPlace
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# `GetCoin` of a cache gets a place for the script

The function copies the amount of the entry. The object of the caller has no script, so the bytes
get their place inside the object or in a new block of the allocator.

Checked claims:

* `giveAmount`: the amount, and the registers with the script.
* `givePlace`: the place for the bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {x d e cell value origin : Word}
  {data : List UInt8} {r u : Nat → Word} {m heap : Memory}

/-- The copy started in the memory `m`. -/
structure GiveRun (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell value : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers and the frame. -/
  frame : GiveFrame p lib H cell r u heap
  /-- The entry. -/
  u19 : u 19 = x
  /-- What has changed. -/
  since : Since H [] (giveRanges r) c m heap
  /-- Only writable bytes have changed. -/
  still : Frozen p m heap
  /-- The amount. -/
  amount : readLE heap (r 12) 8 = value

/-- The registers that the copy keeps. -/
abbrev giveKept : List Nat := [2, 3, 4, 18, 19, 23, 26, 27]

set_option maxRecDepth 65536 in
/-- The first part copies the amount and loads the script. -/
theorem giveAmount (call : GiveCall p H r m) (frame : GiveFrame p lib H cell r u m)
    (source : CoinSource p H (giveRanges r) x value origin data d m)
    (empty : readLE m (r 12 + 36#64) 4 = 0#64) (u10 : u 10 = x) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 48#64, u, m⟩
      (Reached (coreRV64CacheGetCoinBase + 300#64) fun q out =>
        GiveRun p lib H cell value 0 r m x q out ∧ GiveText r d data.length q ∧
          readLE out (r 12 + 36#64) 4 = 0#64 ∧ q 22 = 0#64) := by
  obtain ⟨stack, stackTaken, object, objectTaken, apart, -⟩ := call
  obtain ⟨own, taken, amount, script, -, -, few, nodeOff, -⟩ := source
  have gap := nodeOff _ (.tail _ (.head _))
  obtain ⟨held, u18, u23⟩ := frame
  have size := script.size
  rw [BitVec.add_assoc] at size
  change readLE m (x + 108#64) 4 = _ at size
  have differ : r 12 + 8#64 ≠ x + 80#64 := apart_ne (j := 8) (k := 8)
    ((gap.mono (part_slice (o := 8) (by omega))).mono_right (part_slice (o := 80) (by omega)))
    (by decide) (by decide)
  have place := script.place
  clear script
  have setting := held.setting
  have top := held.top
  have start := fun _ : Unit => held
  have code' := setting.code .cacheGetCoin
  have own' := own.toShown
  rv_run code' 86
  rw [ite_eq_right differ]
  have low : Part (r 12, 8) (r 12, 48) := .head (by omega)
  refine leads_known (known := fun q => q 8 = r 12 + 8#64 ∧ q 9 = x + 80#64 ∧ q 19 = x ∧
    q 18 = r 12 ∧ Keeps [2, 3, 4, 18, 23, 26, 27] q u) ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩ ?_
  rintro q ⟨q8, q9, q19, q18, kept⟩
  refine leads_pause (known := fun out => Changes [(r 12, 8)] m out ∧
    readLE out (r 12) 8 = value ∧ readLE out (r 12 + 36#64) 4 = 0#64)
    ⟨by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨changes, now, empty'⟩
  have still : Frozen p m mid := changes_frozen changes (by simpa using by region)
  have code' := ((start ()).setting.frozen still).code .cacheGetCoin
  have go (w : Nat → Word) (w9 : w 9 = d) (w21 : w 21 = d + BitVec.ofNat 64 data.length)
      (same : Keeps [2, 3, 4, 8, 18, 19, 23, 26, 27] w q) :
      Leads p lib ⟨coreRV64CacheGetCoinBase + 86#64, w, mid⟩
        (Reached (coreRV64CacheGetCoinBase + 300#64) fun q out =>
          GiveRun p lib H cell value 0 r m x q out ∧ GiveText r d data.length q ∧
            readLE out (r 12 + 36#64) 4 = 0#64 ∧ q 22 = 0#64) := by
    have w8 := (same 8 (by decide)).trans q8
    have w18 := (same 18 (by decide)).trans q18
    have since := Since.changes (H := H) changes (by simpa using taken_part objectTaken low)
    have held := (start ()).after still (changes_copy changes (by simpa using by region))
      ((same 2 (by decide)).trans (kept 2 (by decide))) fun i mem =>
        (same i (by revert i; decide)).trans (kept i (by revert i; decide))
    have run : GiveRun p lib H cell value 0 r m x w mid :=
      ⟨⟨held, w18, ((same 23 (by decide)).trans (kept 23 (by decide))).trans u23⟩,
        (same 19 (by decide)).trans q19, since.parts (by simpa using .inr low), still, now⟩
    clear same start held since changes
    have finish : ∀ z, Keeps [2, 3, 4, 18, 19, 23, 26, 27] z w →
        GiveRun p lib H cell value 0 r m x z mid := fun z same =>
      ⟨⟨run.frame.held.after .refl (fun _ _ => rfl) (same 2 (by decide)) fun i mem =>
        same i (by revert i; decide), (same 18 (by decide)).trans run.frame.u18,
        (same 23 (by decide)).trans run.frame.u23⟩, (same 19 (by decide)).trans run.u19, run.since,
        run.still, run.amount⟩
    clear run
    rv_run code' 300
    rw [add_sub_cancel_word, sext_word (Nat.lt_of_le_of_lt few (by decide))]
    rv_run code' 300
    exact reached ⟨finish _ (by rv_keeps), ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact⟩, empty', by rv_fact⟩
  rcases place with ⟨short, rfl⟩ | ⟨long, at_, own, live⟩
  · rw [ite_eq_left short] at size
    rv_run code' 86
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 86
    rw [up_down (by omega), BitVec.add_comm (BitVec.ofNat 64 data.length)]
    exact go _ (by rv_fact) (by rv_fact) (by rv_keeps)
  · rw [ite_eq_right (by omega)] at size
    rv_run code' 86
    rw [sext_word (by unfold coinScriptLimit at few; omega), toNat_small (by
      unfold coinScriptLimit at few; omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    rv_run code' 86
    have count : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (data.length + 29) +
        18446744073709551587#64)) = BitVec.ofNat 64 data.length := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      change BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 data.length + 0#64)) = _
      rw [BitVec.add_zero]
      exact sext_word (by unfold coinScriptLimit at few; omega)
    rw [count, BitVec.add_comm _ d]
    exact go _ (by rv_fact) (by rv_fact) (by rv_keeps)

/-- One more step of the copy. -/
theorem GiveRun.next {c k : Nat} {q : Nat → Word} {out : Memory} {T : List (Word × Nat)}
    (call : GiveCall p H r m) (run : GiveRun p lib H cell value c r m x u heap)
    (step : Since H [] T k heap out) (still : Frozen p heap out)
    (part : ∀ q ∈ T, (∃ b ∈ [(r 2 - 4208#64, 4096), (r 12 + 8#64, 40)], Part q b) ∨ Unused H m q)
    (kept : Keeps giveKept q u) : GiveRun p lib H cell value (c + k) r m x q out := by
  obtain ⟨stack, stackTaken, object, objectTaken, apart, -⟩ := call
  obtain ⟨⟨held, u18, u23⟩, u19, since, same, amount⟩ := run
  have low : Part (r 12 + 8#64, 40) (r 12, 48) := part_slice (o := 8) (by omega)
  have head : Part (r 2 - 112#64, 112) (r 2 - 4208#64, 4208) := by region
  have copy {a : Word} {n : Nat} (own : H.Owned m a n) (one : Apart (r 2 - 4208#64, 4096) (a, n))
      (two : Apart (r 12 + 8#64, 40) (a, n)) : Copy heap out a a n := by
    refine step.copy (since.owned own) fun q mem => ?_
    rcases part q mem with ⟨b, inside, part⟩ | new
    · refine Apart.mono ?_ part
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact one
      · exact two
    · exact new.apart own
  refine ⟨⟨held.after still (copy (taken_part stackTaken head) (by region) (by region))
    (kept 2 (by decide)) fun i mem => kept i (by revert i; decide), (kept 18 (by decide)).trans u18,
    (kept 23 (by decide)).trans u23⟩, (kept 19 (by decide)).trans u19,
    since.trans step (by simp) fun q mem => (part q mem).imp ?_ id, same.trans still,
    (read_copied (copy (a := r 12) (n := 8) (taken_part objectTaken (.head (by omega)))
      (by region) (by region))).trans amount⟩
  rintro ⟨b, inside, part⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact ⟨_, .head _, part⟩
  · exact ⟨_, .tail _ (.head _), part.trans low⟩

set_option maxRecDepth 65536 in
/-- A long script needs a block. -/
private theorem longPlace (call : GiveCall p H r m) (few : data.length ≤ coinScriptLimit)
    (run : GiveRun p lib H cell value 0 r m x u heap) (text : GiveText r d data.length u)
    (u10 : u 10 = BitVec.ofNat 64 data.length) (u22 : u 22 = 0#64) (long : 28 < data.length) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 316#64, u, heap⟩
      (Reached (coreRV64CacheGetCoinBase + 140#64) fun q out =>
        GiveRun p lib H cell value 1 r m x q out ∧ GiveText r d data.length q ∧
        q 22 = 29#64 ∧ ∃ e, TempPlace p H (r 12, 48) m (r 12 + 8#64) data.length e out) := by
  obtain ⟨u8, u9, u20, u21, u24⟩ := text
  have next := fun _ : Unit => run
  have start := fun _ : Unit => call
  have since := run.since
  have u18 := run.frame.u18
  have top := run.frame.held.top
  have setting := run.frame.held.setting
  obtain ⟨stack, stackTaken, object, objectTaken, apart, room⟩ := call
  have heaps := setting.heaps
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, -⟩ := id setting.host
  have costs : units data.length = 1 := by
    unfold units
    unfold coinScriptLimit at few
    omega
  have small : data.length ≤ largeLimit := few.trans (by decide)
  have room' : ∃ j, H.room heap (j + units data.length) := by
    obtain ⟨j, room⟩ := room
    exact ⟨j, costs ▸ since.room _ room⟩
  have pos : 0 < data.length := by omega
  clear run room
  have code' := setting.code .cacheGetCoin
  rv_run code'
  rv_heap (leads_malloc (n := data.length) heaps) with q mid same keeps grant
  have still : Frozen p heap mid := by assumption
  obtain ⟨g, q10⟩ : ∃ g, q 10 = g := ⟨_, rfl⟩
  rw [q10] at grant
  have live : g ≠ 0#64 := grant.nonzero
  have fresh : Unused H heap (g, data.length) := unused_grant grant
  rv_run code'
  rw [ite_eq_right live]
  rv_run code'
  have place : Owned p.readable p.writable 1 (g, 0) := by
    have fits : g.toNat + 0 ≤ 2 ^ 64 := (BitVec.isLt g).le
    exact ⟨⟨Nat.mod_one _, fits, fun i lt => absurd lt (Nat.not_lt_zero i)⟩, fits,
      fun i lt => absurd lt (Nat.not_lt_zero i)⟩
  have source : Shown p.readable 1 (r 12 + 8#64, 0) :=
    (owned_slice object (o := 8) (k := 0) (by omega)).toShown
  have none (a b : Word) (n : Nat) : Apart (a, n) (b, 0) := fun _ _ hit =>
    absurd hit (Nat.not_lt_zero _)
  have two := none (r 2 - 112#64 - 4096#64) g 4096
  have gap := none g (r 12 + 8#64) 0
  rv_call (leads_copy (n := 0) (al := 1) (be := 1) bytes) with w out changes _
  have still₂ : Frozen p heap out := still.trans (changes_frozen changes (by
    simpa using ⟨place.write, by region⟩))
  rv_run code' 140
  refine leads_known (known := fun z => z 22 = 29#64 ∧ Keeps [2, 3, 4, 8, 9, 18, 19, 20, 21, 23, 24,
    26, 27] z u) ⟨by rv_fact, by rv_keeps⟩ ?_
  rintro z ⟨z22, kept⟩
  refine leads_pause (known := fun fin => Changes [(r 12 + 8#64, 12)] out fin ∧
    readLE fin (r 12 + 8#64) 8 = g) ⟨by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨stores, ptr⟩
  have low : r 2 - 112#64 - 4096#64 = r 2 - 4208#64 := by rw [BitVec.sub_sub]; rfl
  rw [low] at changes grant
  have still₃ : Frozen p out fin := changes_frozen stores (by simpa using by region)
  have grown := Since.grant grant
  have part : Part (r 12 + 8#64, 12) (r 12 + 8#64, 40) := .head (by omega)
  have own := grown.owned (since.owned (taken_part objectTaken
    (show Part (r 12 + 8#64, 40) (r 12, 48) from part_slice (o := 8) (by omega))))
  have ownS := grown.owned (since.owned (taken_part stackTaken
    (show Part (r 2 - 4208#64, 4096) (r 2 - 4208#64, 4208) from .head (by omega))))
  have more : Since H [] [(r 2 - 4208#64, 4096), (r 12 + 8#64, 40)] 0 mid fin := by
    refine Since.changes (fun y out' => ?_) ?_
    · rw [stores y (outside_iff.mpr ?_), changes y (outside_iff.mpr ?_)]
      · simpa using ⟨fun hit => absurd hit (Nat.not_lt_zero _), outside_iff.mp out' _ (.head _)⟩
      · simpa using fun hit => outside_iff.mp out' _ (.tail _ (.head _)) (part y hit)
    · simpa using ⟨ownS, own⟩
  have whole := (grown.parts (T := [(r 2 - 4208#64, 4096), (r 12 + 8#64, 40)]) (by
    simpa using .inl .refl)).trans more (by simp) fun q mem => .inl ⟨q, mem, .refl⟩
  rw [costs] at whole
  exact reached ⟨(next ()).next (start ()) whole (still₂.trans still₃)
    (fun q mem => .inl ⟨q, mem, .refl⟩) fun i mem => kept i (by revert i; decide),
    ⟨(kept 8 (by decide)).trans u8, (kept 9 (by decide)).trans u9, (kept 20 (by decide)).trans u20,
      (kept 21 (by decide)).trans u21, (kept 24 (by decide)).trans u24⟩, z22, g,
    .block grant since long (part_slice (o := 8) (by omega)) objectTaken more ptr⟩

set_option maxRecDepth 65536 in
/-- The function gets the place for the bytes. -/
theorem givePlace (call : GiveCall p H r m) (few : data.length ≤ coinScriptLimit)
    (run : GiveRun p lib H cell value 0 r m x u heap) (text : GiveText r d data.length u)
    (empty : readLE heap (r 12 + 36#64) 4 = 0#64) (u22 : u 22 = 0#64) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 300#64, u, heap⟩
      (Reached (coreRV64CacheGetCoinBase + 140#64) fun q out =>
        GiveRun p lib H cell value 1 r m x q out ∧ GiveText r d data.length q ∧
        q 22 = (if data.length ≤ 28 then 0#64 else 29#64) ∧
        ∃ e, TempPlace p H (r 12, 48) m (r 12 + 8#64) data.length e out) := by
  have next := fun _ : Unit => run
  have start := fun _ : Unit => call
  have old := fun _ : Unit => text
  obtain ⟨u8, u9, u20, u21, u24⟩ := text
  have setting := run.frame.held.setting
  have u18 := run.frame.u18
  have object := call.object
  have taken := call.objectTaken
  have code' := setting.code .cacheGetCoin
  clear run call setting
  have limit : data.length < 2 ^ 31 := Nat.lt_of_le_of_lt few (by decide)
  have signed : (BitVec.ofNat 64 data.length).toInt = data.length := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [toNat_small (by omega)]; omega),
      toNat_small (by omega)]
  rv_run code' 136 312
  rw [up_down (by omega), signed]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have short : data.length ≤ 28 := by omega
    rw [ite_eq_left short]
    rv_run code' 140
    refine leads_known (known := fun q => Keeps giveKept q u ∧ GiveText r d data.length q ∧
      q 22 = 0#64) ⟨by clear u18; rv_keeps, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact⟩, by rv_fact⟩ ?_
    rintro q ⟨kept, text, q22⟩
    exact reached ⟨(next ()).next (T := []) (k := 1) (start ()) (Since.refl.less (by omega)) .refl
      (by simp) kept, text, q22, _, .inline (by region) short
        (part_slice (o := 8) (by omega)) taken⟩
  · have long : 28 < data.length := by omega
    rw [ite_eq_right (by omega : ¬data.length ≤ 28)]
    rv_run code' 316 136
    rw [toNat_small (by omega), ite_eq_right (by omega)]
    exact longPlace (start ()) few ((next ()).next (T := []) (k := 0) (start ()) Since.refl .refl
      (by simp) (by clear u18; rv_keeps)) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact⟩ (by rv_fact) (by rv_fact) long

end BtcLean.Impl.ISA.RV64.Chain
