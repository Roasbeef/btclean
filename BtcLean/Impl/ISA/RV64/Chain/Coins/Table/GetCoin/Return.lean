import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Bytes
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Start

/-!
# `GetCoin` of a cache copies the entry and returns

The entry has the coin of the set for the outpoint. It has no coin if the coin is spent, and then
the answer is zero.

Checked claims:

* `giveReturn`: the last part of the function restores the registers.
* `GiveStarted.missing`: the answer without an entry.
* `GiveStarted.spent`, `GiveStarted.found`: the answers for an entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H}
  {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {k : Nat} {cell : Word}
  {r u : Nat → Word} {m heap : Memory}

/-- What the caller has after the last step. -/
def GiveDone (p : Permissions) (H : Heap (Data p)) (B : CoinBase p H) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (k : Nat) (r : Nat → Word) (m : Memory) (answer : Word)
    (heap : Memory) : Prop :=
  Through H (cacheRoom B (r 10)) F [stackBelow (r 2) (k + 208), (r 12, 48)] (B.cost + 8) m heap ∧
    ∃ F', CacheStands p H coreRV64CacheSlots B (r 10) coins F' heap ∧
      GotCoin p H (r 12) (coins.lookup o) F F' answer m heap

set_option maxRecDepth 65536 in
/-- The last part of the function. -/
theorem giveReturn (site : GiveSite p lib H B coins F o k cell r m)
    (frame : GiveFrame p lib H cell r u heap) (done : GiveDone p H B coins F o k r m (u 10) heap) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 228#64, u, heap⟩
      (GetBack (cacheBase B) (k + 208) r coins F o m) := by
  obtain ⟨stack, -⟩ := site.frame
  have link := site.link
  obtain ⟨⟨setting, u2, kept, saved, sg⟩, -, u23⟩ := frame
  simp only [SavedAt, and_true] at saved
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25⟩ := saved
  obtain ⟨-, -, -, guard, guardFixed, -, -⟩ := id setting.host
  have code' := setting.code .cacheGetCoin
  rv_run code'
  rv_run code'
  have keeps := done.1.keeps
  refine handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) keeps ?_
  obtain ⟨through, F', view, got⟩ := done
  refine ⟨through, F', view, ?_⟩
  exact got

/-- The ranges of the copy are parts of the ranges of the function. -/
theorem give_parts (deep : 4352 ≤ k) :
    ∀ q ∈ giveRanges r, ∃ t ∈ [stackBelow (r 2) (k + 208), (r 12, 48)], Part q t := by
  have whole : Part (r 2 - 4208#64, 4208) (stackBelow (r 2) (k + 208)) :=
    below_head (a := r 2) (j := 4208) (n := k + 208) (by omega)
  have low : Part (r 2 - 4208#64, 4096) (r 2 - 4208#64, 4208) := by region
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, .head _, low.trans whole⟩, _, .tail _ (.head _), .refl⟩

/-- The copy has what it needs. -/
theorem GiveStarted.call (site : GiveSite p lib H B coins F o k cell r m)
    (start : GiveStarted p H B coins F o k r m u heap) : GiveCall p H r heap := by
  obtain ⟨z, w, under, G, holds, step, -⟩ := start
  have round := site.round
  have deep := site.deep
  have whole : Part (r 2 - 4208#64, 4208) (stackBelow (r 2) (k + 208)) :=
    below_head (a := r 2) (j := 4208) (n := k + 208) (by omega)
  have own := below_owned site.stack (i := 0) (j := 4208) (by omega) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at own
  obtain ⟨takenS, -⟩ := step.stays site.stackTaken site.off
  obtain ⟨takenO, -⟩ := step.stays site.objectTaken fun f mem =>
    site.apart f (List.mem_append_left _ mem)
  refine ⟨own, taken_part takenS whole, site.object, takenO,
    (site.apart _ (List.mem_append_right _ (.head _))).mono whole, ?_⟩
  obtain ⟨j, room⟩ := site.room
  refine ⟨j, cacheRoom_heap (B := B) (v := r 10) (step.through.room (j + 1) ?_)⟩
  have eq : j + (cacheBase B).cost = j + 1 + (B.cost + 7) := by
    change j + (B.cost + 8) = _
    omega
  rw [← eq]
  exact room

/-- The ranges of the copy are apart from the cache. -/
theorem GiveStarted.off (site : GiveSite p lib H B coins F o k cell r m)
    {F' : List (Word × Nat)} {c : Nat}
    (step : ViewStep p H (cacheRoom B (r 10)) F [stackBelow (r 2) (k + 208)] c m F' heap) :
    ∀ q ∈ giveRanges r, ∀ f ∈ F', Apart q f := by
  have one := (step.stays site.stackTaken site.off).2
  have two := (step.stays site.objectTaken fun f mem =>
    site.apart f (List.mem_append_left _ mem)).2
  intro q mem f inside
  obtain ⟨t, here, part⟩ := give_parts site.deep q mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl
  · exact ((one f inside).mono_right part).symm
  · exact ((two f inside).mono_right part).symm

/-- The object of the caller has no coin before the copy. -/
theorem GiveStarted.empty (site : GiveSite p lib H B coins F o k cell r m)
    (start : GiveStarted p H B coins F o k r m u heap) :
    readLE heap (r 12 + 36#64) 4 = 0#64 := by
  obtain ⟨z, w, under, G, holds, step, -⟩ := start
  have copy := step.copy site.objectTaken site.apart
  exact (read_copied (copy_slice copy (o := 36) (k := 4) (by omega))).trans site.empty.2

/-- The function has not found an entry. -/
theorem GiveStarted.missing (site : GiveSite p lib H B coins F o k cell r m)
    (start : GiveStarted p H B coins F o k r m u heap) (u10 : u 10 = 0#64)
    (setting : CoinSetting p lib H cell heap) :
    GiveDone p H B coins F o k r m 0#64 heap := by
  have empty := start.empty site
  obtain ⟨z, w, under, G, holds, step, found⟩ := start
  have short := site.view.1
  refine ⟨(step.through.less (fun _ _ => cacheRoom_less) (by omega)).parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩), _, ⟨short, z, w, under, G, rfl, holds⟩, ?_⟩
  rcases found with ⟨-, none⟩ | ⟨e, mem, -, eq⟩
  · rw [none]
    exact ⟨rfl, by rw [empty]; decide, step.spread⟩
  · have own := (holds.cache.entries e mem).own.toShown
    exact absurd (eq.symm.trans u10) (setting.host.live (a := e.node) (by region))

/-- The cache after the copy. -/
theorem GiveStarted.copied (site : GiveSite p lib H B coins F o k cell r m)
    (start : GiveStarted p H B coins F o k r m u heap) {out : Memory}
    (since : Since H [] (giveRanges r) 1 heap out) (still : Frozen p heap out) :
    ∃ F', CacheStands p H coreRV64CacheSlots B (r 10) coins F' out ∧
      (∀ f ∈ F', H.Owned heap f.1 f.2) ∧
      (∀ x, H.taken m x → Outside F x → H.taken heap x) ∧
      ViewStep p H (cacheRoom B (r 10)) F [stackBelow (r 2) (k + 208), (r 12, 48)] (B.cost + 8) m
        F' out := by
  obtain ⟨z, w, under, G, holds, step, -⟩ := start
  have clear : ∀ q ∈ [] ++ giveRanges r, ∀ f ∈ z.ranges (r 10) ++ G, Apart q f :=
    GiveStarted.off site step
  have next : ViewStep p H (cacheRoom B (r 10)) (z.ranges (r 10) ++ G) (giveRanges r) 1 heap
      (z.ranges (r 10) ++ G) out :=
    .beside since still (holds.room_after (S := []) since.plain still clear)
  refine ⟨_, ⟨site.view.1, z, w, under, G, rfl, holds.after (S := []) since.plain still clear⟩,
    fun f mem => (List.mem_append.mp mem).elim (holds.cache.all_taken f) (B.taken holds.base f),
    fun x own out => step.through.used x own out, ?_⟩
  refine (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans next
    fun q mem => .inl ?_
  obtain ⟨t, here, part⟩ := give_parts site.deep q mem
  exact ⟨t, List.mem_append_right _ here, part⟩

/-- The answer for a spent coin. -/
theorem GiveStarted.spent (site : GiveSite p lib H B coins F o k cell r m)
    (start : GiveStarted p H B coins F o k r m u heap) {origin e : Word} {out : Memory}
    (gone : coins.lookup o = none) (since : Since H [] (giveRanges r) 1 heap out)
    (still : Frozen p heap out) (copied : CoinCopied p H heap (r 12) spentValue origin [] e out) :
    GiveDone p H B coins F o k r m 0#64 out := by
  obtain ⟨F', view, -, -, step⟩ := start.copied site since still
  refine ⟨step.through, F', view, ?_⟩
  rw [gone]
  refine ⟨rfl, ?_, step.spread⟩
  have size := copied.script.size
  rw [BitVec.add_assoc] at size
  rw [show r 12 + 36#64 = r 12 + (8#64 + 28#64) from rfl, size]
  decide

/-- The answer for a coin. -/
theorem GiveStarted.found (site : GiveSite p lib H B coins F o k cell r m)
    (start : GiveStarted p H B coins F o k r m u heap) {e : Word} {c : Coin} {out : Memory}
    (here : coins.lookup o = some c) (since : Since H [] (giveRanges r) 1 heap out)
    (still : Frozen p heap out) (unspent : c.output.value.toBitVec ≠ spentValue)
    (high : c.provenance.height < 2 ^ 31)
    (copied : CoinCopied p H heap (r 12) c.output.value.toBitVec
      (BitVec.ofNat 64 (coinCode c.provenance)) c.output.scriptPubKey.code.val e out) :
    GiveDone p H B coins F o k r m 1#64 out := by
  obtain ⟨F', view, owned, used, step⟩ := start.copied site since still
  have object := (step.stays site.objectTaken fun f mem =>
    site.apart f (List.mem_append_left _ mem)).1
  obtain ⟨amount, script, fresh, code⟩ := copied
  refine ⟨step.through, F', view, ?_⟩
  rw [here]
  refine ⟨by decide, e, ⟨site.object, object, amount, unspent, script,
    fun b mem => (fresh b mem).1, code, high⟩, fun x own off => ?_, fun b mem f inside => ?_⟩
  · refine outside_iff.mpr fun f mem hit => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact outside_iff.mp (step.spread x own off) f mem hit
    · exact (fresh f mem).2 x hit (used x own off)
  · exact ((fresh b mem).2.apart (owned f inside)).symm

end BtcLean.Impl.ISA.RV64.Chain
