import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Copy

/-!
# `GetCoin` of a cache copies the bytes of the script

Checked claims:

* `giveSize`: the function writes the size word and loads the address of the place.
* `giveBytes`: the loop that copies the bytes.
* `giveCode`: the function copies the code word and tests the amount.
* `giveCopy`: all of the copy.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {x d e cell value origin : Word}
  {data : List UInt8} {r u : Nat → Word} {m heap : Memory}

/-- The size word of a script object. -/
abbrev sizeWord (n : Nat) : Word := BitVec.ofNat 64 (if n ≤ 28 then n else n + 29)

/-- It fits 32 bits. -/
private theorem sizeWord_low {n : Nat} (small : n + 29 < 2 ^ 31) :
    ((sizeWord n >>> 0).setWidth 32).setWidth 64 = sizeWord n := by
  rw [BitVec.ushiftRight_zero, sizeWord]
  have few : (if n ≤ 28 then n else n + 29) < 2 ^ 32 := by split <;> omega
  generalize (if n ≤ 28 then n else n + 29) = z at few ⊢
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The size word. -/
theorem giveSize (call : GiveCall p H r m) (few : data.length ≤ coinScriptLimit)
    (run : GiveRun p lib H cell value 1 r m x u heap) (text : GiveText r d data.length u)
    (u22 : u 22 = (if data.length ≤ 28 then 0#64 else 29#64))
    (place : TempPlace p H (r 12, 48) m (r 12 + 8#64) data.length e heap) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 140#64, u, heap⟩
      (Reached (coreRV64CacheGetCoinBase + 158#64) fun q out =>
        GiveRun p lib H cell value 1 r m x q out ∧
        TempPlace p H (r 12, 48) m (r 12 + 8#64) data.length e out ∧
        readLE out (r 12 + 36#64) 4 = sizeWord data.length ∧ q 8 = e ∧ q 9 = d ∧
        q 20 = BitVec.ofNat 64 data.length ∧ q 21 = d + BitVec.ofNat 64 data.length) := by
  have next := fun _ : Unit => run
  have start := fun _ : Unit => call
  obtain ⟨u8, u9, u20, u21, u24⟩ := text
  have setting := run.frame.held.setting
  have u18 := run.frame.u18
  have since := run.since
  have object := call.object
  have taken := call.objectTaken
  have code' := setting.code .cacheGetCoin
  clear run call setting
  have limit : data.length + 29 < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.add_le_add_right few 29)
    (by decide)
  have total : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 data.length +
      if data.length ≤ 28 then 0#64 else 29#64)) = sizeWord data.length := by
    unfold sizeWord
    split
    · rw [BitVec.add_zero, sext_word (by omega)]
    · rw [← BitVec.ofNat_add, sext_word (by omega)]
  rv_run code' 158
  rw [total]
  refine leads_known (known := fun q => Keeps giveKept q u ∧ q 8 = r 12 + 8#64 ∧ q 9 = d ∧
    q 20 = BitVec.ofNat 64 data.length ∧ q 21 = d + BitVec.ofNat 64 data.length ∧ q 18 = r 12)
    ⟨by clear u18; rv_keeps, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro q ⟨kept, q8, q9, q20, q21, q18⟩
  refine leads_pause (known := fun out => Changes [(r 12 + 36#64, 4)] heap out ∧
    readLE out (r 12 + 36#64) 4 = sizeWord data.length ∧
    readLE out (r 12 + 8#64) 8 = readLE heap (r 12 + 8#64) 8) ⟨by rv_fact, by
      rv_fact; exact sizeWord_low limit, by rv_fact⟩ ?_
  rintro out ⟨stores, size, ptr⟩
  have part : Part (r 12 + 36#64, 4) (r 12, 48) := part_slice (o := 36) (by omega)
  have still : Frozen p heap out := changes_frozen stores (by simpa using by region)
  have step := Since.changes (H := H) stores (by simpa using since.owned (taken_part taken part))
  have place' := place.after step fun _ => ptr
  have run (w : Nat → Word) (same : Keeps [2, 3, 4, 18, 19, 23, 26, 27] w q) :=
    (next ()).next (q := w) (start ()) step still (by
      simpa using .inl (.inr (by region))) fun i mem => (same i mem).trans (kept i mem)
  have code' := (run q fun _ _ => rfl).frame.held.setting.code .cacheGetCoin
  have finish (w : Nat → Word) (w8 : w 8 = e)
      (same : Keeps [2, 3, 4, 9, 18, 19, 20, 21, 23, 26, 27] w q) :
      Reached (coreRV64CacheGetCoinBase + 158#64) (fun q out =>
        GiveRun p lib H cell value 1 r m x q out ∧
        TempPlace p H (r 12, 48) m (r 12 + 8#64) data.length e out ∧
        readLE out (r 12 + 36#64) 4 = sizeWord data.length ∧ q 8 = e ∧ q 9 = d ∧
        q 20 = BitVec.ofNat 64 data.length ∧ q 21 = d + BitVec.ofNat 64 data.length)
        ⟨coreRV64CacheGetCoinBase + 158#64, w, out⟩ :=
    ⟨rfl, run w fun i mem => same i (by revert i; decide), place', size, w8,
      (same 9 (by decide)).trans q9, (same 20 (by decide)).trans q20,
      (same 21 (by decide)).trans q21⟩
  have at_ := place'.place
  clear run place place' next start step stores ptr
  unfold sizeWord
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have short : data.length ≤ 28 := by
      by_contra long
      rw [ite_eq_right long, toNat_small (by omega)] at yes
      omega
    obtain ⟨-, rfl⟩ := at_.resolve_right fun h => absurd h.1 (by omega)
    exact .done (finish q q8 fun _ _ => rfl)
  · have long : 28 < data.length := by
      by_contra short
      rw [ite_eq_left (by omega), toNat_small (by omega)] at no
      omega
    obtain ⟨-, -, block, -⟩ := at_.resolve_left fun h => absurd h.1 (by omega)
    rv_run code' 158
    exact .done (finish _ (by rv_fact) (by rv_keeps))

/-- One round of the copy. -/
private theorem giveByte {i n : Nat} (code : Linked p CoreCoinsRV64.image heap)
    (ready : MoveReady 15 8 13 p e d n i u) (off : Apart (e, n) (d, n)) (lt : i < n) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 168#64, u, heap⟩
      (MoveRound 15 8 [2, 3, 4, 13, 18, 19, 23, 26, 27] e d
        (coreRV64CacheGetCoinBase + 168#64) (coreRV64CacheGetCoinBase + 184#64) n i u heap) := by
  obtain ⟨from_, to_, u15, u8, u13⟩ := ready
  have code' := code .cacheGetCoin
  have gap : Apart (e + BitVec.ofNat 64 i, 1) (d + BitVec.ofNat 64 i, 1) :=
    ((off.mono_right (part_slice (by omega))).symm.mono_right (part_slice (by omega))).symm
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 168 184
  rw [step, step]
  exact .done ⟨rfl, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The bytes. -/
theorem giveBytes (call : GiveCall p H r m)
    (source : CoinSource p H (giveRanges r) x value origin data d m)
    (run : GiveRun p lib H cell value 1 r m x u heap)
    (place : TempPlace p H (r 12, 48) m (r 12 + 8#64) data.length e heap)
    (size : readLE heap (r 12 + 36#64) 4 = sizeWord data.length) (u8 : u 8 = e) (u9 : u 9 = d)
    (u20 : u 20 = BitVec.ofNat 64 data.length) (u21 : u 21 = d + BitVec.ofNat 64 data.length) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 158#64, u, heap⟩
      (Reached (coreRV64CacheGetCoinBase + 184#64) fun q out =>
        GiveRun p lib H cell value 1 r m x q out ∧ TempScript p H (r 12 + 8#64) data e out ∧
          ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b) := by
  have few := source.few
  obtain ⟨shown, textTaken, textOff⟩ := source.text
  have setting := run.frame.held.setting
  have limit : data.length < 2 ^ 31 := Nat.lt_of_le_of_lt few (by decide)
  have finish (q : Nat → Word) (out : Memory) (stores : Changes [(e, data.length)] heap out)
      (spells : Spells e data out) (kept : Keeps giveKept q u) :
      GiveRun p lib H cell value 1 r m x q out ∧ TempScript p H (r 12 + 8#64) data e out ∧
        ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b := by
    have low : (e, data.length) ∈ [(e, data.length)] := .head _
    have away : Apart (e, data.length) (r 12 + 36#64, 4) := place.off
      (part_slice (o := 36) (by omega)) (by have := call.object; region)
    have size' : readLE out (r 12 + 36#64) 4 = sizeWord data.length :=
      (read_copied (changes_copy stores (by simpa using away))).trans size
    have still : Frozen p heap out := changes_frozen stores (by simpa using place.own.write)
    refine ⟨run.next (k := 0) call (Since.changes stores (by simpa using place.used run.since))
      still (List.forall_mem_singleton.mpr ?_) kept, (place.fill run.since stores).script ?_ spells,
      fun b mem => ?_⟩
    · rcases place.place with ⟨short, rfl⟩ | ⟨-, -, -, -, fresh⟩
      · exact .inl ⟨_, .tail _ (.head _), .head (by omega)⟩
      · exact .inr fresh
    · rw [BitVec.add_assoc]
      exact size'
    · obtain ⟨long, rfl⟩ := mem_block.mp mem
      obtain ⟨-, nonzero, -, -, fresh⟩ := place.place.resolve_left fun h => absurd h.1 (by omega)
      exact ⟨nonzero, fresh⟩
  have gap : Apart (e, data.length) (d, data.length) := by
    rcases place.place with ⟨short, rfl⟩ | ⟨-, -, -, -, fresh⟩
    · exact (textOff _ (.tail _ (.head _))).mono ((Part.head (by omega)).trans
        (part_slice (a := r 12) (n := 48) (o := 8) (k := 40) (by omega)))
    · exact fresh.apart textTaken
  have spells := (source.after run.since).script.same
  have own := place.own
  have wrap := place.wrap
  have code' := setting.code .cacheGetCoin
  clear run place size
  rv_run code' 168 184
  by_cases empty : data = []
  · rw [ite_eq_left (by rw [empty]; exact BitVec.add_zero _)]
    exact reached (finish _ _ .refl (by rw [empty]; exact fun i lt => absurd lt (Nat.not_lt_zero
      i)) (by rv_keeps))
  have pos : 0 < data.length := List.length_pos_iff.mpr empty
  rw [ite_eq_right (ends_apart pos (by omega))]
  refine leads_known (known := fun q => Keeps giveKept q u ∧ q 15 = d ∧ q 8 = e ∧
    q 13 = e + BitVec.ofNat 64 data.length) ⟨by rv_keeps, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro w ⟨kept, w15, w8, w13⟩
  refine (leads_moveBytes (x := 15) (y := 8) (z := 13)
    (regs := [2, 3, 4, 13, 18, 19, 23, 26, 27]) pos (by decide)
    (fun i w now lt still ready => giveByte (setting.code.frozen still) ready gap lt) shown spells
    gap own wrap w15 w8 w13).mono ?_
  rintro ⟨pc, q, out⟩ ⟨at_, stores, same, all⟩
  dsimp only at at_ stores same all
  subst at_
  exact ⟨rfl, finish q out stores same fun i mem =>
    (all i (by revert i; decide)).trans (kept i mem)⟩

/-- The amount with the test of the caller. -/
abbrev foundWord (value : Word) : Word := if value = spentValue then 0#64 else 1#64

/-- The test adds one to the amount. -/
private theorem found_word (value : Word) :
    (if 0 < (value + 1#64).toNat then 1#64 else 0#64) = foundWord value := by
  have iff : 0 < (value + 1#64).toNat ↔ ¬value = spentValue := by
    rw [Nat.pos_iff_ne_zero, ne_eq, ← BitVec.toNat_zero (w := 64), BitVec.toNat_inj, not_iff_not]
    unfold spentValue
    bv_decide
  unfold foundWord
  by_cases spent : value = spentValue
  · rw [ite_eq_left spent, ite_eq_right fun yes => iff.mp yes spent]
  · rw [ite_eq_right spent, ite_eq_left (iff.mpr spent)]

/-- What the caller's object at `a` has after the copy. -/
structure CoinCopied (p : Permissions) (H : Heap (Data p)) (m : Memory) (a value origin : Word)
    (data : List UInt8) (e : Word) (heap : Memory) : Prop where
  /-- The amount. -/
  amount : readLE heap a 8 = value
  /-- The script. -/
  script : TempScript p H (a + 8#64) data e heap
  /-- A block of the script is new. -/
  fresh : ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b
  /-- The code word. -/
  code : readLE heap (a + 40#64) 4 = origin

set_option maxRecDepth 65536 in
/-- The code word and the answer. -/
theorem giveCode (call : GiveCall p H r m)
    (source : CoinSource p H (giveRanges r) x value origin data d m)
    (run : GiveRun p lib H cell value 1 r m x u heap)
    (script : TempScript p H (r 12 + 8#64) data e heap)
    (fresh : ∀ b ∈ scriptBlock e data.length, b.1 ≠ 0#64 ∧ Unused H m b) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 184#64, u, heap⟩
      (Reached (coreRV64CacheGetCoinBase + 228#64) fun q out =>
        GiveRun p lib H cell value 1 r m x q out ∧ q 10 = foundWord value ∧
          CoinCopied p H m (r 12) value origin data e out) := by
  have now := source.after run.since
  have own := now.own
  have code := now.code
  have object := call.object
  have gap : Apart (r 12, 48) (x, 120) := source.nodeOff _ (.tail _ (.head _))
  have next := fun _ : Unit => run
  have start := fun _ : Unit => call
  have setting := run.frame.held.setting
  have u18 := run.frame.u18
  have u19 := run.u19
  have amount := run.amount
  have code' := setting.code .cacheGetCoin
  clear run call setting source now
  rv_run code' 228
  rw [found_word]
  refine leads_known (known := fun q => Keeps giveKept q u ∧ q 10 = foundWord value)
    ⟨by clear u18 u19; rv_keeps, by rv_fact⟩ ?_
  rintro q ⟨kept, q10⟩
  refine leads_pause (known := fun out => Changes [(r 12 + 40#64, 4)] heap out ∧
    readLE out (r 12 + 40#64) 4 = origin) ⟨by rv_fact, by
      rv_fact
      rw [← code]
      exact code_moved _ _ _⟩ ?_
  rintro out ⟨stores, copied⟩
  have part : Part (r 12 + 40#64, 4) (r 12, 48) := part_slice (o := 40) (by omega)
  have since := (next ()).since
  have takenH := since.owned (start ()).objectTaken
  have step := Since.changes (H := H) stores (by simpa using taken_part takenH part)
  have still : Frozen p heap out := changes_frozen stores (by simpa using by region)
  have run := (next ()).next (q := q) (start ()) step still (by
    simpa using .inl (.inr (by region))) kept
  exact reached ⟨run, q10, run.amount, script.after (taken_part takenH (part_slice (o := 8)
    (by omega))) step (by simpa using by region) (fun b mem => by
      simpa using (((fresh b mem).2.apart (start ()).objectTaken).mono_right part).symm)
    fun b mem => (fresh b mem).1, fresh, copied⟩

/-- The copy of a coin object. -/
theorem giveCopy (call : GiveCall p H r m) (frame : GiveFrame p lib H cell r u m)
    (source : CoinSource p H (giveRanges r) x value origin data d m)
    (empty : readLE m (r 12 + 36#64) 4 = 0#64) (u10 : u 10 = x) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 48#64, u, m⟩
      (Reached (coreRV64CacheGetCoinBase + 228#64) fun q out =>
        GiveRun p lib H cell value 1 r m x q out ∧ q 10 = foundWord value ∧
          ∃ e, CoinCopied p H m (r 12) value origin data e out) := by
  refine (giveAmount call frame source empty u10).bind fun t hold => ?_
  obtain ⟨at_, run, text, empty, q22⟩ := hold
  obtain ⟨_, q, out⟩ := t
  dsimp only at at_ run text empty q22
  subst at_
  refine (givePlace call source.few run text empty q22).bind fun t hold => ?_
  obtain ⟨at_, run, text, q22, e, place⟩ := hold
  obtain ⟨_, q, out⟩ := t
  dsimp only at at_ run text q22 place
  subst at_
  refine (giveSize call source.few run text q22 place).bind fun t hold => ?_
  obtain ⟨at_, run, place, size, q8, q9, q20, q21⟩ := hold
  obtain ⟨_, q, out⟩ := t
  dsimp only at at_ run place size q8 q9 q20 q21
  subst at_
  refine (giveBytes call source run place size q8 q9 q20 q21).bind fun t hold => ?_
  obtain ⟨at_, run, script, fresh⟩ := hold
  obtain ⟨_, q, out⟩ := t
  dsimp only at at_ run script fresh
  subst at_
  exact (giveCode call source run script fresh).mono fun t hold =>
    ⟨hold.1, hold.2.1, hold.2.2.1, e, hold.2.2.2⟩

end BtcLean.Impl.ISA.RV64.Chain
