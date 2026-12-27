import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Copied
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Call
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Site

/-!
# `GetCoin` of a cache returns on x86-64

The function tests its guard, restores the registers of its caller and returns.

Checked claims:

* `giveReturn`: the caller has the result of `GetCoin`.
* `GiveStarted.missing`, `GiveStarted.spent`, `GiveStarted.found`: the three results.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheHolds CacheShape CacheStands CoinBase CoinCopied GotCoin
  Since SpentAt Through ViewStep below_head below_owned cacheRoom cacheRoom_heap cacheRoom_less
  changes_frozen coinCode copy_slice spentValue stackBelow taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {k : Nat} {fs a answer : Word}
  {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- What the caller has after the last step. -/
def GiveDone (p : Permissions) (H : Heap (UserData p)) (B : CoinBase (user p) H) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (k : Nat) (r : Nat → Word) (m : Memory) (answer : Word)
    (heap : Memory) : Prop :=
  Through H (cacheRoom B (r 7)) F [stackBelow (r 4) (k + 208), (r 2, 48)] (B.cost + 8) m heap ∧
    ∃ F', CacheStands (user p) H coreAMD64CacheSlots B (r 7) coins F' heap ∧
      GotCoin (user p) H (r 2) (coins.lookup o) F F' answer m heap

set_option maxRecDepth 65536 in
/-- The last part of the function. -/
theorem giveReturn (site : GiveSite p lib H B coins F o k fs r m)
    (frame : GiveFrame p lib H fs r u m heap)
    (done : GiveDone p H B coins F o k r m (((u 0).setWidth 8).setWidth 64) heap) :
    Leads p lib ⟨coreAMD64CacheGetCoinBase + 264#64, u, g, heap, fs⟩
      (GetBack (cacheBase B) (k + 208) r f fs coins F o m) := by
  obtain ⟨stack, -, -⟩ := site.low
  have link := site.link
  obtain ⟨setting, df, u4, u3, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := setting.code .cacheGetCoin
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have read : RV64.Span (reads p) (r 4 - 104#64) 104 := stack.read
  have top := site.top
  x_run code'
  x_run code'
  obtain ⟨through, F', view, got⟩ := done
  refine handed_back rfl (by x_fact) ?_ (by
    simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 2),
      ite_eq_right (by decide : ¬(48 : Nat) = 3), ite_eq_right (by decide : ¬(48 : Nat) = 4),
      ite_eq_right (by decide : ¬(48 : Nat) = 5), ite_eq_right (by decide : ¬(48 : Nat) = 12),
      ite_eq_right (by decide : ¬(48 : Nat) = 13),
      ite_eq_right (by decide : ¬(48 : Nat) = 14),
      ite_eq_right (by decide : ¬(48 : Nat) = 15)] using df) through.keeps
    ⟨through, F', view, by simpa only [↓readPut] using got⟩
  intro i mem
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [↓readPut]

/-- The ranges of the copy are parts of the ranges of the function. -/
theorem give_parts (deep : 4360 ≤ k) :
    ∀ q ∈ giveRanges r, ∃ t ∈ [stackBelow (r 4) (k + 208), (r 2, 48)], Part q t := by
  have whole : Part (r 4 - 4192#64, 4192) (stackBelow (r 4) (k + 208)) :=
    below_head (a := r 4) (j := 4192) (n := k + 208) (by omega)
  have low : Part (r 4 - 4192#64, 4112) (r 4 - 4192#64, 4192) := by region
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, .head _, low.trans whole⟩, _, .tail _ (.head _), .refl⟩

/-- The copy has what it needs. -/
theorem GiveStarted.call (site : GiveSite p lib H B coins F o k fs r m)
    (start : GiveStarted p H B coins F o k r m a heap) : GiveCall p H r heap := by
  obtain ⟨z, w, under, G, holds, step, -⟩ := start
  have round := site.round
  have deep := site.deep
  have own := below_owned (p := user p) site.stack (i := 80) (j := 4120) (by omega) (by omega)
  rw [stackBelow, BitVec.sub_sub,
    show BitVec.ofNat 64 80 + BitVec.ofNat 64 4120 = 4200#64 from rfl] at own
  have whole : Part (r 4 - 4200#64, 4208) (r 4 - BitVec.ofNat 64 (k + 208), k + 216) := by
    have part := below_head (a := r 4 + 8#64) (j := 4208) (n := k + 216) (by omega)
    have one : r 4 + 8#64 - BitVec.ofNat 64 4208 = r 4 - 4200#64 := by
      rw [show (BitVec.ofNat 64 4208 : Word) = 4200#64 + 8#64 from rfl]
      generalize r 4 = y
      bv_omega
    have two : r 4 + 8#64 - BitVec.ofNat 64 (k + 216) = r 4 - BitVec.ofNat 64 (k + 208) := by
      rw [show k + 216 = k + 208 + 8 from rfl, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (k + 208) = x
      bv_omega
    rwa [stackBelow, stackBelow, one, two] at part
  obtain ⟨takenS, -⟩ := step.stays site.stackTaken site.off
  obtain ⟨takenO, -⟩ := step.stays site.objectTaken fun f mem =>
    site.apart f (List.mem_append_left _ mem)
  refine ⟨own, taken_part takenS whole, site.object, takenO,
    (site.apart _ (List.mem_append_right _ (.head _))).mono whole, ?_⟩
  obtain ⟨j, room⟩ := site.room
  refine ⟨j, cacheRoom_heap (B := B) (v := r 7) (step.through.room (j + 1) ?_)⟩
  have eq : j + (cacheBase B).cost = j + 1 + (B.cost + 7) := by
    change j + (B.cost + 8) = _
    omega
  rw [← eq]
  exact room

/-- The object of the caller is apart from the view and from the stack below the call. -/
theorem GiveSite.beside (site : GiveSite p lib H B coins F o k fs r m) :
    ∀ q ∈ F ++ [stackBelow (r 4) (k + 208)], Apart q (r 2, 48) :=
  List.forall_mem_append.mpr
    ⟨fun q mem => site.apart q (List.mem_append_left _ mem), List.forall_mem_singleton.mpr
      ((site.apart _ (List.mem_append_right _ (.head _))).mono (.head (by omega)))⟩

/-- The ranges of the copy are apart from the cache. -/
theorem GiveStarted.off (site : GiveSite p lib H B coins F o k fs r m)
    {F' : List (Word × Nat)} {c : Nat}
    (step : ViewStep (user p) H (cacheRoom B (r 7)) F [stackBelow (r 4) (k + 208)] c m F' heap) :
    ∀ q ∈ giveRanges r, ∀ f ∈ F', Apart q f := by
  have one := (step.stays site.stackTaken site.off).2
  have two := (step.stays site.objectTaken fun f mem =>
    site.apart f (List.mem_append_left _ mem)).2
  intro q mem f inside
  obtain ⟨t, here, part⟩ := give_parts site.deep q mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl
  · exact ((one f inside).mono_right (part.trans (.head (by omega)))).symm
  · exact ((two f inside).mono_right part).symm

/-- The object of the caller has no coin before the copy. -/
theorem GiveStarted.empty (site : GiveSite p lib H B coins F o k fs r m)
    (start : GiveStarted p H B coins F o k r m a heap) :
    readLE heap (r 2 + 36#64) 4 = 0#64 := by
  obtain ⟨z, w, under, G, holds, step, -⟩ := start
  have copy := step.copy site.objectTaken site.beside
  exact (read_copied (copy_slice copy (o := 36) (k := 4) (by omega))).trans site.empty.2

/-- The function has not found an entry. -/
theorem GiveStarted.missing (site : GiveSite p lib H B coins F o k fs r m)
    (start : GiveStarted p H B coins F o k r m a heap) (zero : a = 0#64)
    (setting : CoinSetting p lib H fs heap) :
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
    exact absurd (eq.symm.trans zero) (setting.host.live (a := e.node) (by
      have : Shown (reads p) 8 (e.node, 120) := own
      region))

/-- The cache after the copy. -/
theorem GiveStarted.copied (site : GiveSite p lib H B coins F o k fs r m)
    (start : GiveStarted p H B coins F o k r m a heap) {out : Memory}
    (since : Since H [] (giveRanges r) 1 heap out) (still : Frozen (user p) heap out) :
    ∃ F', CacheStands (user p) H coreAMD64CacheSlots B (r 7) coins F' out ∧
      (∀ f ∈ F', H.Owned heap f.1 f.2) ∧
      (∀ x, H.taken m x → Outside F x → H.taken heap x) ∧
      ViewStep (user p) H (cacheRoom B (r 7)) F [stackBelow (r 4) (k + 208), (r 2, 48)]
        (B.cost + 8) m F' out := by
  obtain ⟨z, w, under, G, holds, step, -⟩ := start
  have clear : ∀ q ∈ [] ++ giveRanges r, ∀ f ∈ z.ranges (r 7) ++ G, Apart q f :=
    GiveStarted.off site step
  have next : ViewStep (user p) H (cacheRoom B (r 7)) (z.ranges (r 7) ++ G) (giveRanges r) 1 heap
      (z.ranges (r 7) ++ G) out :=
    .beside since still (holds.room_after (S := []) since.plain still clear)
  refine ⟨_, ⟨site.view.1, z, w, under, G, rfl, holds.after (S := []) since.plain still clear⟩,
    fun f mem => (List.mem_append.mp mem).elim (holds.cache.all_taken f) (B.taken holds.base f),
    fun x own out => step.through.used x own out, ?_⟩
  refine (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans next
    fun q mem => .inl ?_
  obtain ⟨t, here, part⟩ := give_parts site.deep q mem
  exact ⟨t, List.mem_append_right _ here, part⟩

/-- The answer for a spent coin. -/
theorem GiveStarted.spent (site : GiveSite p lib H B coins F o k fs r m)
    (start : GiveStarted p H B coins F o k r m a heap) {origin e : Word} {out : Memory}
    (gone : coins.lookup o = none) (since : Since H [] (giveRanges r) 1 heap out)
    (still : Frozen (user p) heap out)
    (copied : CoinCopied (user p) H heap (r 2) spentValue origin [] e out) :
    GiveDone p H B coins F o k r m 0#64 out := by
  obtain ⟨F', view, -, -, step⟩ := start.copied site since still
  refine ⟨step.through, F', view, ?_⟩
  rw [gone]
  refine ⟨rfl, ?_, step.spread⟩
  have size := copied.script.size
  rw [BitVec.add_assoc] at size
  rw [show r 2 + 36#64 = r 2 + (8#64 + 28#64) from rfl, size]
  decide

/-- The answer for a coin. -/
theorem GiveStarted.found (site : GiveSite p lib H B coins F o k fs r m)
    (start : GiveStarted p H B coins F o k r m a heap) {e : Word} {c : Coin} {out : Memory}
    (here : coins.lookup o = some c) (since : Since H [] (giveRanges r) 1 heap out)
    (still : Frozen (user p) heap out) (unspent : c.output.value.toBitVec ≠ spentValue)
    (high : c.provenance.height < 2 ^ 31)
    (copied : CoinCopied (user p) H heap (r 2) c.output.value.toBitVec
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

end BtcLean.Impl.ISA.X86.Chain
