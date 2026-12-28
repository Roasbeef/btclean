import BtcLean.Impl.ISA.BlockImages.BtcdCacheAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceView
import BtcLean.Impl.ISA.RV64.Chain.Go.TakeOne
import BtcLean.Impl.ISA.X86.Chain.Go.CoinMap
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The lookup in btcd's map slice on x86-64

  `sliceView` shows a map slice as one map. `get` takes the lock, asks each map for the
  key and frees the lock with a deferred call.

  Checked claims:
  * `leads_sliceGetUnlock`: the deferred call frees the lock.
  * `leads_sliceGet`: `(*mapSlice).get` returns the pointer of the outpoint in the first map
    that has it, and whether one does.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able CoinMapView Given Now Pool SliceAt SliceMapData keyAt key_same
  mem_sliceParts same_off same_trans shown_word sliceParts sliceValue sliceValue_at sliceView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : Flags} {fs : Word} {ms : List (Word × Nat)} {f' : List (BitVec 8) → Option Word} {n : Nat}

set_option maxRecDepth 65536 in
/-- The deferred call of `get` frees the lock. Its argument is in the closure at RDX. -/
theorem leads_sliceGetUnlock {p : Word} (code : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [(p, 4)] [(r 2 + 8#64, 8)] (G.deep + 32) 0)
    (lock : Owned (reads G.p) (writes G.p) 4 (p, 4))
    (closure : Shown (reads G.p) 8 (r 2 + 8#64, 8))
    (arg : readLE m (r 2 + 8#64) 8 = p) (taken : readLE m p 4 = 1#64) :
    Leads G.p G.lib ⟨btcdAMD64CacheGetUnlockBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CacheGetUnlockBase, r, f, m, fs⟩ [(p, 4)] 0 fun _ heap =>
        readLE heap p 4 = 0#64) := by
  xgo_start 24
  xgo_run
  xgo_return
  simp only [readMemory]
  decide

set_option maxRecDepth 65536 in
/-- The loop asks the maps from the number `i` on. -/
private theorem leads_sliceEach (lib : CoinMapLibrary G V) {p a sp : Word}
    {maps : List SliceMapData} (at_ : SliceAt G.base.p V m p ms n a maps)
    (top : sp = r 4 + 18446744073709551504#64) (link : Canonical (readLE m (r 4) 8))
    (slot : Shown (reads G.p) 8 (r 4, 8)) (thread : r 14 = G.thread) (zero : r 46 = 0#64)
    (zero' : r 47 = 0#64) (under : sp.toNat + 8 ≤ G.top)
    (frame : Owned (reads G.p) (writes G.p) 8 (sp, 112))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48)) (past : Apart (p, 8) (r 4, 8))
    (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory), i + j = maps.length →
      Now G.base S ⟨r 4, [(r 4 + 8#64, 48)] ++ ms, 0, m⟩ sp (G.deep + 48)
        [(sp, 112), (r 4 + 8#64, 48)] [(sp, 112), (r 4 + 8#64, 48), (r 4, 8)] [] 0 heap →
      Pool G.base S ⟨r 4, (r 4 + 8#64, 48) :: ms, 0, m⟩ sp
        [(sp, 112), (r 4 + 8#64, 48), (r 4, 8)] ms heap →
      Linked G.p BtcdCacheAMD64.image heap →
      (∀ x ∈ maps.take i, x.2.2 (keyAt m (r 4 + 8#64) 36) = none) →
      keyAt heap (r 4 + 8#64) 36 = keyAt m (r 4 + 8#64) 36 →
      readLE heap (r 4) 8 = readLE m (r 4) 8 →
      readLE heap (sp + 104#64) 8 = r 5 →
      readLE heap (sp + 96#64) 8 = sp + 80#64 →
      readLE heap (sp + 80#64) 8 = btcdAMD64CacheGetUnlockBase →
      readLE heap (sp + 88#64) 8 = p →
      readLE heap (sp + 64#64) 8 = a →
      readLE heap (sp + 48#64) 8 = BitVec.ofNat 64 maps.length →
      readLE heap p 4 = 1#64 →
      (∀ s ∈ sliceParts p a maps, Same s m heap) →
      q 4 = sp + 8#64 → q 14 = G.thread → Forward q → q 46 = 0#64 → q 47 = 0#64 →
      q 0 = BitVec.ofNat 64 i → q 6 = a → q 7 = BitVec.ofNat 64 maps.length →
      Leads G.p G.lib ⟨0x7c2fe0#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64CacheGetBase, r, f, m, fs⟩ ([(r 4 + 8#64, 48)] ++ ms) 0
          fun q heap => (sliceView G.base.p V).holds heap p ms (sliceValue maps) n ∧
            q 0 = (sliceValue maps (keyAt m (r 4 + 8#64) 36)).getD 0#64 ∧
            q 3 = if (sliceValue maps (keyAt m (r 4 + 8#64) 36)).isSome then 1#64
              else 0#64) := by
  induction j with
  | zero =>
    intro i q g heap eq now pool code none_ key ret base pointer closure arg array count taken same
      q4 q14 forward' low' high' q0 q6 q7
    obtain rfl : i = maps.length := by omega
    have few := at_.few
    have lock : Owned (reads G.p) (writes G.p) 8 (p, 8) := at_.owned
    have off : Apart (p, 8) (sp, 112) := pool.away _ at_.lock _ List.mem_cons_self
    obtain ⟨now, last, -⟩ := now.pick pool at_.lock (ks := sliceParts p a maps) at_.parts
      at_.parts_clear
    have still := now.world.still
    have unlock : Canonical btcdAMD64CacheGetUnlockBase := by
      unfold Canonical btcdAMD64CacheGetUnlockBase
      decide
    xgo_run
    rw [ite_eq_left (le_refl _)]
    xgo_run
    xgo_keep last (leads_sliceGetUnlock (p := p) ?scode ?sready ?sowned ?sclosure ?sarg
      ?staken) with q' heap' freed
    have up : sp + 112#64 = r 4 := by rw [top]; bv_omega
    have back : readLE heap' (sp + 112#64) 8 = readLE m (r 4) 8 := by
      rw [up]
      have stores : Changes [(sp, 112)] heap (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 1
          (Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 8 heap (sp + 56#64) 0#64) (sp + 38#64) 0#64)
          (sp + 39#64) 0#64) sp 8138831#64) := by region
      have kept : Same (r 4, 8) heap heap' := same_trans (same_off stores (by rw [top]; region))
        fun x hit => spares (r 4, 8) (by simp) x hit
          (outside_iff.mpr (List.forall_mem_singleton.mpr fun other => by
            have low : (x - p).toNat < 4 := other
            exact past x (show (x - p).toNat < 8 by omega) hit))
      exact (kept.read fun _ hit => hit).trans ret
    have sound : Canonical (readLE heap' (sp + 112#64) 8) := by rw [back]; exact link
    have seen : Shown (reads G.p) 8 (sp + 112#64, 8) := by rw [up]; exact slot
    have next : sp + 120#64 = r 4 + 8#64 := by rw [top]; bv_omega
    xgo_run
    rw [next]
    xgo_return
    have absent : sliceValue maps (keyAt m (r 4 + 8#64) 36) = none := by
      rw [List.take_length] at none_
      exact List.findSome?_eq_none_iff.mpr none_
    rw [absent]
    exact ⟨⟨a, maps, at_.moved lib.toCoinMapRules freed
      (fun s mem => same_trans (same s mem) (bytes s mem)), rfl⟩, rfl, rfl⟩
  | succ j ih =>
    intro i q g heap eq now pool code none_ key ret base pointer closure arg array count taken same
      q4 q14 forward' low' high' q0 q6 q7
    have lt : i < maps.length := by omega
    have few := at_.few
    have mem : maps[i] ∈ maps := List.getElem_mem lt
    have still := now.world.still
    have both := (pool.sub (ks := maps[i].2.1) (at_.among _ mem)).join pool
    have more : ¬(BitVec.ofNat 64 maps.length).toInt ≤ (BitVec.ofNat 64 i).toInt := by
      rw [toInt_small (by omega), toInt_small (by omega)]
      omega
    have link' : readLE heap (a + BitVec.ofNat 64 i <<< 3) 8 = maps[i].1 := by
      rw [index_eight]
      refine ((same _ (.tail _ (.head _))).read fun x hit => ?_).trans (at_.links i lt)
      have hit : (x - (a + BitVec.ofNat 64 (8 * i))).toNat < 8 := hit
      change (x - a).toNat < 8 * maps.length
      bv_omega
    have cell : Shown (reads G.p) 8 (a + BitVec.ofNat 64 i <<< 3, 8) := by
      rw [index_eight]
      exact shown_word at_.shown lt
    have kept : ∀ mid, Changes [(sp, 112)] heap mid →
        readLE mid (a + BitVec.ofNat 64 i <<< 3) 8 = maps[i].1 := fun mid stores => by
      rw [index_eight] at link' ⊢
      refine ((pool.same (by region) stores _ at_.cells).read fun x hit => ?_).trans link'
      have hit : (x - (a + BitVec.ofNat 64 (8 * i))).toNat < 8 := hit
      change (x - a).toNat < 8 * maps.length
      bv_omega
    have spot : sp + 120#64 = r 4 + 8#64 := by rw [top]; bv_omega
    have far : Away (r 4 + 8#64, 36) [(sp, 112)] := by rw [top]; region
    have keyed : ∀ mid, Changes [(sp, 112)] heap mid →
        keyAt mid (sp + 120#64) 36 = keyAt m (r 4 + 8#64) 36 := fun mid stores => by
      rw [spot]
      exact (key_same (same_off stores far)).trans key
    xgo_run
    rw [ite_eq_right more]
    xgo_run
    rw [kept _ (by region)]
    refine leads_coinHas (ms := maps[i].2.1) (f := maps[i].2.2) (n := n)
      (b := keyAt m (r 4 + 8#64) 36) lib now both ?kmap ?ktype ?kstores ?klink ?khigh ?kclear
      ?kforward ?klow ?khigh_ ?ktop ?kthread ?kdeep ?ksub ?kuse ?kinner ?kown ?kshown ?kkey
      ?kfar fun q' g' heap' q4' same' forward'' was now still' spares' out frozen => ?_
    case klink => simp only [readMemory, canonical_literal, Nat.reducePow, Nat.reduceLT]
    case kmap =>
      simp only [↓readPut]
      exact lib.toCoinMapRules.same (at_.each _ mem) fun s own =>
        (same_trans (same s (mem_sliceParts mem own))
          (pool.same (by region) (by region : Changes [(sp, 112)] heap _) s
            (at_.among _ mem s own)))
    case kkey =>
      simp only [↓readPut]
      exact keyed _ (by region)
    case kown =>
      simp only [↓readPut]
      rw [spot]
      region
    case kshown =>
      simp only [↓readPut]
      rw [spot]
      have bound : (r 4 + 8#64).toNat + 48 ≤ 2 ^ 64 := args.read.1
      exact ⟨Nat.mod_one _, show (r 4 + 8#64).toNat + 36 ≤ 2 ^ 64 by omega,
        fun j lt => args.read.2 j (show j < 48 by change j < 36 at lt; omega)⟩
    all_goals try simp only [↓readPut]
    all_goals first
      | exact q14 | exact forward' | exact low' | exact high' | rfl | omega | decide
      | region | skip
    x_transport frozen
    obtain ⟨both', bytes, shown', value, found⟩ := out
    try simp only [readMemory]
    xgo_run
    have keep : ∀ (b : Word) (k : Nat),
        Covered [(b, k)] [(sp, 112), (r 4 + 8#64, 48), (r 4, 8)] →
        Away (b, k) [(sp + 8#64, 24)] → Away (b, k) [(sp + 40#64, 8), (sp, 8)] →
        readLE heap' b k = readLE heap b k := fun b k cover far far' => by
      have same : Same (b, k) heap heap' := fun x hit => by
        obtain ⟨u, one, part⟩ := cover _ (.head _)
        have stores : Changes [(sp + 40#64, 8), (sp, 8)] heap (Btcd.RiscV.storeLE 8
            (Btcd.RiscV.storeLE 8 heap (sp + 40#64) (BitVec.ofNat 64 i)) sp 8138751#64) := by
          region
        exact (spares' u one x (part x hit)
          (outside_iff.mpr fun v two other => far v two x hit other)).trans
          (same_off stores far' x hit)
      exact same.read fun _ hit => hit
    have slots (o : Word) (low : 48 ≤ o.toNat) (high : o.toNat + 8 ≤ 112) :
        readLE heap' (sp + o) 8 = readLE heap (sp + o) 8 :=
      keep _ _ (by region) (by region) (by region)
    cases hit : maps[i].2.2 (keyAt m (r 4 + 8#64) 36) with
    | none =>
      rw [hit] at found
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at found
      rw [ite_eq_left found]
      xgo_run 0xa0
      refine ih (i + 1) _ _ heap' (by omega) now
        (both'.sub fun s h => List.mem_append_right _ h) code ?nabsent ?nkey ?nret ?nbase
        ?npointer ?nclosure ?narg ?narray ?ncount ?ntaken ?nparts ?n4 ?n14 ?nfw ?n46 ?n47 ?n0
        ?n6 ?n7
      case nabsent =>
        intro x mem'
        rw [List.take_add_one, List.getElem?_eq_getElem lt] at mem'
        rcases List.mem_append.mp mem' with mem' | mem'
        · exact none_ x mem'
        · obtain rfl : x = maps[i] := by simpa using mem'
          exact hit
      case nkey =>
        have same : Same (r 4 + 8#64, 36) heap heap' := fun x inside => by
          have inside' : (x - (r 4 + 8#64)).toNat < 36 := inside
          have stores : Changes [(sp, 112)] heap (Btcd.RiscV.storeLE 8
              (Btcd.RiscV.storeLE 8 heap (sp + 40#64) (BitVec.ofNat 64 i)) sp 8138751#64) := by
            region
          have off' : Away (r 4 + 8#64, 36) [(sp + 8#64, 24)] := by rw [top]; region
          exact (spares' (r 4 + 8#64, 48) (.tail _ (.head _)) x
            (show (x - (r 4 + 8#64)).toNat < 48 by omega)
            (outside_iff.mpr fun u one other => off' u one x inside other)).trans
            (same_off stores far x inside)
        exact (key_same same).trans key
      case nret =>
        refine (keep (r 4) 8 (by region) (by rw [top]; region) ?_).trans ret
        rw [top]
        region
      case nbase => exact (slots 104#64 (by decide) (by decide)).trans base
      case npointer => exact (slots 96#64 (by decide) (by decide)).trans pointer
      case nclosure => exact (slots 80#64 (by decide) (by decide)).trans closure
      case narg => exact (slots 88#64 (by decide) (by decide)).trans arg
      case narray => exact (slots 64#64 (by decide) (by decide)).trans array
      case ncount => exact (slots 48#64 (by decide) (by decide)).trans count
      case ntaken =>
        refine ((bytes _ (List.mem_append_right _ at_.lock)).read fun x inside => ?_).trans taken
        have inside' : (x - p).toNat < 4 := inside
        change (x - p).toNat < 8
        omega
      case nparts =>
        exact fun s own => same_trans (same s own)
          (bytes s (List.mem_append_right _ (at_.parts s own)))
      case n4 => simp only [↓readPut]
      case n14 => simp only [↓readPut]
      case nfw =>
        simp only [Forward, ↓readPut]
        exact forward''
      case n46 => simp only [↓readPut]
      case n47 => simp only [↓readPut]
      case n0 =>
        simp only [↓readPut]
        rw [BitVec.ofNat_add]
      case n6 => simp only [↓readPut]
      case n7 => simp only [↓readPut]
    | some v =>
      rw [hit] at found value
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some] at found value
      have answer := sliceValue_at lt none_ hit
      have first : ∀ s ∈ sliceParts p a maps, Same s m heap' := fun s own =>
        same_trans (same s own) (bytes s (List.mem_append_right _ (at_.parts s own)))
      have closure' := (slots 80#64 (by decide) (by decide)).trans closure
      have pointer' := (slots 96#64 (by decide) (by decide)).trans pointer
      have unlock : Canonical btcdAMD64CacheGetUnlockBase := by
        unfold Canonical btcdAMD64CacheGetUnlockBase
        decide
      have held : readLE heap' p 4 = 1#64 := by
        refine ((bytes _ (List.mem_append_right _ at_.lock)).read fun x inside => ?_).trans taken
        have inside' : (x - p).toNat < 4 := inside
        change (x - p).toNat < 8
        omega
      have off : Apart (p, 8) (sp, 112) := pool.away _ at_.lock _ List.mem_cons_self
      have pool' := both'.sub (ks := ms) fun s h => List.mem_append_right _ h
      obtain ⟨now, last, -⟩ := now.pick pool' at_.lock (ks := sliceParts p a maps) at_.parts
        at_.parts_clear
      have lock : Owned (reads G.p) (writes G.p) 8 (p, 8) := at_.owned
      rw [ite_eq_right (by rw [found]; decide)]
      xgo_run
      xgo_keep last (leads_sliceGetUnlock (p := p) ?ucode ?uready ?uowned ?uclosure ?uarg
        ?utaken) with q2 heap2 freed
      have up : sp + 112#64 = r 4 := by rw [top]; bv_omega
      have back : readLE heap2 (sp + 112#64) 8 = readLE m (r 4) 8 := by
        rw [up]
        have stores : Changes [(sp, 112)] heap' (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 1
            (Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 8 heap' (sp + 56#64) v) (sp + 38#64) 1#64)
            (sp + 39#64) 0#64) sp 8138786#64) := by region
        have kept' : Same (r 4, 8) heap' heap2 :=
          same_trans (same_off stores (by rw [top]; region))
            fun x hit => spares (r 4, 8) (by simp) x hit
              (outside_iff.mpr (List.forall_mem_singleton.mpr fun other => by
                have low : (x - p).toNat < 4 := other
                exact past x (show (x - p).toNat < 8 by omega) hit))
        refine (kept'.read fun _ hit => hit).trans ?_
        refine (keep (r 4) 8 (by region) (by rw [top]; region) ?_).trans ret
        rw [top]
        region
      have sound : Canonical (readLE heap2 (sp + 112#64) 8) := by rw [back]; exact link
      have seen : Shown (reads G.p) 8 (sp + 112#64, 8) := by rw [up]; exact slot
      have next : sp + 120#64 = r 4 + 8#64 := by rw [top]; bv_omega
      xgo_run
      rw [next]
      xgo_return
      rw [answer]
      exact ⟨⟨a, maps, at_.moved lib.toCoinMapRules freed
        (fun s own => same_trans (first s own) (bytes s own)), rfl⟩, rfl, rfl⟩

set_option maxRecDepth 65536 in
/-- `get` returns the pointer of the outpoint on the stack. -/
theorem leads_sliceGet (lib : CoinMapLibrary G V) (code : Linked G.p BtcdCacheAMD64.image m)
    (map : (sliceView G.base.p V).holds m (r 0) ms f' n) (able : ∀ s ∈ ms, Able G.base S s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (past : ∀ s ∈ ms, Away s [(r 4, 8)])
    (ready : Ready G S r m [(r 4 + 8#64, 48)] ms (G.deep + 160) 0) :
    Leads G.p G.lib ⟨btcdAMD64CacheGetBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CacheGetBase, r, f, m, fs⟩ ([(r 4 + 8#64, 48)] ++ ms) 0
        fun q heap => (sliceView G.base.p V).holds heap (r 0) ms f' n ∧
          q 0 = (f' (keyAt m (r 4 + 8#64) 36)).getD 0#64 ∧
          q 3 = if (f' (keyAt m (r 4 + 8#64) 36)).isSome then 1#64 else 0#64) := by
  obtain ⟨a, maps, at_, rfl⟩ := map
  have pool := ready.pool (l := []) (hs := ms) able past (n := 112) (by omega) rfl
  have lock : Owned (reads G.p) (writes G.p) 8 (r 0, 8) := at_.owned
  have word := at_.unlocked
  have few := at_.few
  have head : Shown (reads G.p) 8 (r 0 + 8#64, 24) := at_.seen
  have sep : Apart (r 4 + 8#64, 48) (r 0, 8) := ready.separate.1 _ at_.lock
  xgo_start 104
  replace now := now.widen (hs := ms)
  have narrow : Now G.base S ⟨r 4, [(r 4 + 8#64, 48)] ++ ms, 0, m⟩
      (r 4 + 18446744073709551504#64) (G.deep + 48)
      [(r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 48)]
      [(r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 48), (r 4, 8)] [] 0 m :=
    now.less (by region) (fun s mem => ⟨s, List.mem_append_left ms mem, fun _ hit => hit⟩)
      (by region) (le_refl _) (le_refl _)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool
  have off : Apart (r 0, 8) (r 4 + 18446744073709551504#64, 112) :=
    pool.away _ at_.lock _ List.mem_cons_self
  have free : ∀ mid, Changes [(r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 48)] m mid →
      readLE mid (r 0) 4 = 0#64 :=
    fun mid stores => ((pool.same (by region) stores _ at_.lock).read (by region)).trans word
  have stored : ∀ mid, Changes [(r 4 + 18446744073709551504#64, 112), (r 4 + 8#64, 48),
      (r 0, 8)] m mid → _ := fun mid stores => narrow.commit (hs := ms) pool (stores.mono (by
    intro s mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [at_.lock]))
  have offHead : Apart (r 0 + 8#64, 24) (r 4 + 18446744073709551504#64, 112) :=
    pool.away _ at_.head _ List.mem_cons_self
  have past' := at_.past
  have header : ∀ mid, Changes [(r 4 + 18446744073709551504#64, 112), (r 0, 4)] m mid →
      readLE mid (r 0 + 8#64) 8 = a ∧
        readLE mid (r 0 + 16#64) 8 = BitVec.ofNat 64 maps.length := fun mid stores => by
    have same : Same (r 0 + 8#64, 24) m mid := same_off stores (by region)
    exact ⟨(same.read (by region)).trans at_.array, (same.read (by region)).trans at_.count⟩
  xgo_run 0xa0
  refine leads_sliceEach (S := S) (a := a) (sp := r 4 + 18446744073709551504#64) lib at_
    rfl ?nlink ?nslot ?nthread ?nzero ?nzero' ?nunder ?nframe ?nargs ?npast maps.length
    0 _ _ _ (by omega) ?nnow ?npool ?ncode ?nnone ?nkey ?nret
    ?nbase ?npointer ?nclosure ?narg ?narray ?ncount ?ntaken ?nparts ?n4 ?n14 ?nfw ?n46 ?n47 ?n0
    ?n6 ?n7
  case nnow => exact (stored _ (by region)).1
  case npool => exact (stored _ (by region)).2
  all_goals try simp only [↓readPut, readKnown]
  all_goals have alone : Apart (r 0, 8) (r 4, 8) := past _ at_.lock _ List.mem_cons_self
  case nlink => exact ready.link
  case nslot => exact ready.top
  case nunder => exact below
  case nframe => exact frame
  case nargs => exact spill
  case npast => exact alone
  case ncode => assumption
  case nnone => exact fun x mem => nomatch mem
  case nkey =>
    refine key_same (same_off (w := [(r 4 + 18446744073709551504#64, 112), (r 0, 8)]) ?_ ?apart)
    · region
    · region
  case nret =>
    refine (same_off (w := [(r 4 + 18446744073709551504#64, 112), (r 0, 8)])
      ?_ ?apart2).read fun _ hit => hit
    · region
    · region
  case nbase => simp only [readMemory]
  case npointer =>
    simp only [readMemory]
    bv_omega
  case nclosure =>
    simp only [readMemory]
    rfl
  case narg => simp only [readMemory]
  case narray =>
    simp only [readMemory]
    exact (header _ (by region)).1
  case ncount =>
    simp only [readMemory]
    exact (header _ (by region)).2
  case ntaken =>
    simp only [readMemory]
    rfl
  case nparts =>
    intro s mem
    refine same_off (w := [(r 4 + 18446744073709551504#64, 112), (r 0, 8)]) ?_
      (List.forall_mem_cons.mpr ⟨pool.away _ (at_.parts s mem) _ List.mem_cons_self,
        List.forall_mem_singleton.mpr (at_.parts_clear s mem).symm⟩)
    region
  case n4 => bv_omega
  case nfw =>
    simp only [Forward, ↓readPut]
    exact ready.forward
  case n6 => exact (header _ (by region)).1
  case n7 => exact (header _ (by region)).2

end BtcLean.Impl.ISA.X86.Chain
