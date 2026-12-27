import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.SpendCoin.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.SpendCoin.Site

/-!
# `SpendCoin` gets the entry on x86-64

The function saves its registers and calls `FetchCoin`.

Checked claims:

* `spendStart`: the function reaches the test of the result with the entry of the coin.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheHolds CacheShape CoinBase Entry ViewStep below_apart
  below_head below_owned below_part cacheRoom copy_slice fixed_copy stackBelow taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- `FetchCoin` has returned the entry `e` with the coin. -/
def SpendStarted (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (v fs : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (c : Coin) (k : Nat)
    (r u : Nat → Word) (m heap : Memory) : Prop :=
  SpendFrame p lib H v fs r u m heap ∧ ∃ z G' xs e ys, z.entries = xs ++ e :: ys ∧ e.key = o ∧
    e.coin = some c ∧ u 0 = e.node ∧
    CacheHolds (user p) H coreAMD64CacheSlots B v coins z w under G' heap ∧
    ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 4) (k + 176)] (B.cost + 7)
      m (z.ranges v ++ G') heap

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {c : Coin} {k : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem spendStart (gets : GetsCoins B k lib fs m)
    (site : TakeSite p lib H B v coins s w under G o c k fs r m) :
    Leads p lib ⟨coreAMD64SpendCoinBase, r, f, m, fs⟩ (Reached (coreAMD64SpendCoinBase + 44#64) fs
      fun u heap => SpendStarted p lib H B v fs coins s w under G o c k r u m heap) := by
  obtain ⟨stack, low, part⟩ := site.low
  have setting := site.setting
  have view := site.view
  have df := site.df
  have host := setting.host
  have guard := host.guard
  have guardFixed := host.guardFixed
  have top := site.top
  have deep := site.deep
  have round := site.round
  have call : Owned (reads p) (writes p) 16 (r 4 - 72#64, 72) := by
    have own := below_owned (p := user p) site.stack (i := 0) (j := 72) (n := k + 176)
      (by omega) (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at own
  have callPart : Part (r 4 - 72#64, 72) (stackBelow (r 4) (k + 176)) :=
    below_head (a := r 4) (j := 72) (n := k + 176) (by omega)
  have later : ∀ out, Frozen (user p) m out → GetsCoins B k lib fs out :=
    fun _ still => gets.frozen still
  clear gets
  have code' := setting.code .spendCoin
  x_run code'
  have all : Changes [(r 4 - 72#64, 72)] m
      (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
        (r 4 + 18446744073709551608#64) (r 13)) (r 4 + 18446744073709551600#64) (r 12))
        (r 4 + 18446744073709551592#64) (r 5)) (r 4 + 18446744073709551584#64) (r 3))
        (r 4 + 18446744073709551568#64) (readLE m (fs + 40#64) 8))
        (r 4 + 18446744073709551552#64) 6952124#64) := by region
  generalize eq : storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
      (r 4 + 18446744073709551608#64) (r 13)) (r 4 + 18446744073709551600#64) (r 12))
      (r 4 + 18446744073709551592#64) (r 5)) (r 4 + 18446744073709551584#64) (r 3))
      (r 4 + 18446744073709551568#64) (readLE m (fs + 40#64) 8))
      (r 4 + 18446744073709551552#64) 6952124#64 = mid at all ⊢
  have ret : readLE mid (r 4 - 64#64) 8 = 6952124#64 := by rw [← eq]; x_fact
  have s13 : readLE mid (r 4 - 8#64) 8 = r 13 := by rw [← eq]; x_fact
  have s12 : readLE mid (r 4 - 16#64) 8 = r 12 := by rw [← eq]; x_fact
  have s5 : readLE mid (r 4 - 24#64) 8 = r 5 := by rw [← eq]; x_fact
  have s3 : readLE mid (r 4 - 32#64) 8 = r 3 := by rw [← eq]; x_fact
  have sg : readLE mid (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8 := by rw [← eq]; x_fact
  have back : readLE mid (r 4) 8 = readLE m (r 4) 8 := by rw [← eq]; x_fact
  clear eq
  rw [show r 4 + 18446744073709551552#64 = r 4 - 64#64 by bv_omega]
  have wide : Part (r 4 - 72#64, 72) (r 4 - BitVec.ofNat 64 (k + 176), k + 184) :=
    callPart.trans (.head (by omega))
  have takenF := taken_part site.stackTaken wide
  have off := fun f mem => ((site.off f mem).mono_right wide).symm
  obtain ⟨holds, first⟩ := site.holds.quiet all takenF call.write off
  have first' : ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 4) (k + 176)]
      0 m (s.ranges v ++ G) mid :=
    first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, callPart⟩)
  obtain ⟨point, still⟩ := (first.parts (T := [(r 4 - BitVec.ofNat 64 (k + 176), k + 184)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, wide⟩)).point site.point site.still
  have setting' := site.setting.frozen first.still
  have lowIn : Part (stackBelow (r 4 - BitVec.ofNat 64 64) (k + 112))
      (stackBelow (r 4) (k + 176)) := below_part (by omega)
  obtain ⟨takenH, offH⟩ := first'.stays site.stackTaken site.off
  have down : r 4 - 64#64 - BitVec.ofNat 64 (k + 112) = r 4 - BitVec.ofNat 64 (k + 176) := by
    rw [show k + 176 = k + 112 + 64 from rfl, BitVec.ofNat_add,
      show BitVec.ofNat 64 64 = 64#64 from rfl]
    generalize BitVec.ofNat 64 (k + 112) = y
    bv_omega
  have inner : FetchSite p lib H B v coins s w under G o k fs
      (put (put (put (put (put r 13 (r 6)) 12 v) 5 (r 2)) 4 (r 4 - 64#64)) 0 0#64) mid := by
    refine ⟨setting', ?link, ?df, ?stack, ?top, ?stackTaken, site.deep, round, holds, ?off,
      site.target, ?view, ?point, ?still, ?room⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => x_fact
    case stack => exact below_owned (p := user p) site.stack (by omega) (by omega)
    case top =>
      have := call.toShown
      region
    case stackTaken =>
      rw [down]
      exact taken_part takenH (.head (by omega))
    case off =>
      rw [down]
      exact fun f mem => (site.off f mem).mono_right (.head (by omega))
    case point => exact point
    case still =>
      rw [down]
      refine still.imp id fun both => ⟨both.1, fun c mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 c (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono (.head (by omega))
    case room => exact site.room.imp fun j room => first.through.room _ room
  refine leads_handed (leads_fetchCoin (later mid first.still) inner) host.keep ?_
  intro q g heap top' kept' df' _ done frozen
  simp only [↓readPut] at top' done ⊢
  obtain ⟨z, G', holds', next, found⟩ := done
  rw [ret]
  have means := holds'.means.here
  rcases found with ⟨-, none⟩ | ⟨e, mem, key, q0⟩
  · rw [site.found] at none
    simp at none
  obtain ⟨xs, ys, order⟩ := List.append_of_mem mem
  have stored : Part (r 4 - 56#64, 64) (r 4 - BitVec.ofNat 64 (k + 176), k + 184) := part
  have copy : Copy mid heap (r 4 - 48#64) (r 4 - 48#64) 56 := by
    have fits : (r 4 - BitVec.ofNat 64 (k + 176)).toNat + (k + 176) ≤ 2 ^ 64 := site.stack.write.1
    have inside : Part (r 4 - 48#64, 56) (r 4 - 56#64, 64) := by region
    refine next.copy (taken_part takenH (inside.trans stored)) (List.forall_mem_append.mpr
      ⟨fun f mem => (site.off f mem).mono_right (inside.trans stored),
        List.forall_mem_singleton.mpr ?_⟩)
    exact (below_apart (a := r 4 - 64#64) (j := k + 112) (n := 72) (by omega)).mono_right
      (by region)
  have q4 : q 4 = r 4 - 56#64 := by rw [top']; bv_omega
  have keep (i : Nat) (mem : i ∈ saved) := kept' i mem
  have q5 : q 5 = r 2 := (keep 5 (by decide)).trans (by simp only [↓readPut])
  have q12 : q 12 = v := (keep 12 (by decide)).trans (by simp only [↓readPut])
  have q14 : q 14 = r 14 := (keep 14 (by decide)).trans (by simp only [↓readPut])
  have q15 : q 15 = r 15 := (keep 15 (by decide)).trans (by simp only [↓readPut])
  have frame : SpendFrame p lib H v fs r q m heap := by
    have guardNow : readLE mid (fs + 40#64) 8 = readLE m (fs + 40#64) 8 :=
      read_copied (fixed_copy (p := user p) first.still guardFixed)
    have guardThen : readLE heap (fs + 40#64) 8 = readLE mid (fs + 40#64) 8 :=
      read_copied (fixed_copy (p := user p) frozen guardFixed)
    have word : ∀ o : Nat, o + 8 ≤ 56 → readLE heap (r 4 - 48#64 + BitVec.ofNat 64 o) 8 =
        readLE mid (r 4 - 48#64 + BitVec.ofNat 64 o) 8 := fun o fit =>
      read_copied (copy_slice copy (o := o) (k := 8) fit)
    have at_ : ∀ o d : Nat, d + o = 48 →
        r 4 - 48#64 + BitVec.ofNat 64 o = r 4 - BitVec.ofNat 64 d := fun o d sum => by
      rw [show (48#64 : Word) = BitVec.ofNat 64 d + BitVec.ofNat 64 o by
        rw [← BitVec.ofNat_add, sum]]
      generalize BitVec.ofNat 64 o = x
      generalize BitVec.ofNat 64 d = y
      bv_omega
    have save : ∀ o d : Nat, o + 8 ≤ 56 → d + o = 48 →
        readLE heap (r 4 - BitVec.ofNat 64 d) 8 = readLE mid (r 4 - BitVec.ofNat 64 d) 8 :=
      fun o d fit sum => at_ o d sum ▸ word o fit
    have link' : readLE heap (r 4) 8 = readLE mid (r 4) 8 := by
      have := word 48 (by omega)
      rwa [show r 4 - 48#64 + BitVec.ofNat 64 48 = r 4 from BitVec.sub_add_cancel _ _] at this
    exact ⟨setting'.frozen frozen, df', q4, q5, q12, q14, q15, link'.trans back,
      (save 40 8 (by omega) rfl).trans s13, (save 32 16 (by omega) rfl).trans s12,
      (save 24 24 (by omega) rfl).trans s5, (save 16 32 (by omega) rfl).trans s3,
      (save 0 48 (by omega) rfl).trans (sg.trans (guardThen.trans guardNow).symm)⟩
  have all' := first'.trans next (List.forall_mem_singleton.mpr
    (.inl ⟨_, List.mem_append_right _ (.head _), by
      change Part (r 4 - 64#64 - BitVec.ofNat 64 (k + 112), k + 112) _
      rw [down]
      exact .head (by omega)⟩))
  rw [Nat.zero_add] at all'
  exact reached ⟨frame, z, G', xs, e, ys, order, key, (means e mem).symm.trans (key ▸ site.found),
    q0, holds', all'⟩

end BtcLean.Impl.ISA.X86.Chain
