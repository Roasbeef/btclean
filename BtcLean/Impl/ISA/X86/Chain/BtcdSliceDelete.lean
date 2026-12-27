import BtcLean.Impl.ISA.BlockImages.BtcdCacheAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceView
import BtcLean.Impl.ISA.RV64.Chain.Go.TakeOne
import BtcLean.Impl.ISA.X86.Chain.Go.CoinMapDelete
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # Removing an outpoint from btcd's map slice on x86-64

  `delete` takes the lock, removes the key from each map and frees the lock with a deferred
  call. The storage of the maps may change.

  Checked claims:
  * `leads_sliceDeleteUnlock`: the deferred call frees the lock.
  * `leads_sliceDelete`: after `(*mapSlice).delete` no map has the outpoint, and all other
    outpoints keep their pointers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able CoinMapRules CoinMapView Fresh Given Now Pool SliceBody
  SliceMapData keyAt key_same mem_sliceParts same_off same_trans shown_word sliceParts
  sliceParts_set sliceRest sliceRest_parts sliceValue sliceValue_removed sliceView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The deferred call of `delete` frees the lock. Its argument is in the closure at RDX. -/
theorem leads_sliceDeleteUnlock {p : Word} (code : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [(p, 4)] [(r 2 + 8#64, 8)] (G.deep + 32) 0)
    (lock : Owned (reads G.p) (writes G.p) 4 (p, 4))
    (closure : Shown (reads G.p) 8 (r 2 + 8#64, 8))
    (arg : readLE m (r 2 + 8#64) 8 = p) (taken : readLE m p 4 = 1#64) :
    Leads G.p G.lib ⟨btcdAMD64CacheDeleteUnlockBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CacheDeleteUnlockBase, r, f, m, fs⟩ [(p, 4)] 0 fun _ heap =>
        readLE heap p 4 = 0#64) := by
  xgo_start 24
  xgo_run
  xgo_return
  simp only [readMemory]
  decide

variable {ms : List (Word × Nat)} {f' : List (BitVec 8) → Option Word} {n : Nat}

set_option maxRecDepth 65536 in
/-- The loop removes the key from the maps from the number `i` on. -/
private theorem leads_sliceDeleteEach (lib : CoinMapDelete G V) (rules : CoinMapRules V)
    {p a sp : Word} {maps : List SliceMapData}
    (top : sp = r 4 + 18446744073709551536#64) (link : Canonical (readLE m (r 4) 8))
    (slot : Shown (reads G.p) 8 (r 4, 8)) (thread : r 14 = G.thread) (zero : r 46 = 0#64)
    (zero' : r 47 = 0#64)
    (under : sp.toNat + 8 ≤ G.top) (frame : Owned (reads G.p) (writes G.p) 8 (sp, 80))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (lock : Owned (reads G.p) (writes G.p) 8 (p, 8)) (past : Apart (p, 8) (r 4, 8))
    (few : maps.length < 2 ^ 31) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (cur : List SliceMapData),
      i + j = maps.length →
      Now G.base S ⟨r 4, [(r 4 + 8#64, 48)] ++ ms, 0, m⟩ sp (G.deep + 48)
        [(sp, 80), (r 4 + 8#64, 48)] [(sp, 80), (r 4 + 8#64, 48), (r 4, 8)] [] 0 heap →
      Pool G.base S ⟨r 4, (r 4 + 8#64, 48) :: ms, 0, m⟩ sp
        [(sp, 80), (r 4 + 8#64, 48), (r 4, 8)] ((p, 8) :: sliceParts p a cur) heap →
      Linked G.p BtcdCacheAMD64.image heap →
      SliceBody G.base.p V heap p ((p, 8) :: sliceParts p a cur) n a cur →
      (∀ s ∈ (p, 8) :: sliceParts p a cur, Fresh G.base m heap ms s) →
      cur.length = maps.length →
      (∀ k (h : k < cur.length) (h' : k < maps.length), k < i →
        cur[k].2.2 = Function.update maps[k].2.2 (keyAt m (r 4 + 8#64) 36) none) →
      (∀ k (h : k < cur.length) (h' : k < maps.length), i ≤ k → cur[k].2.2 = maps[k].2.2) →
      keyAt heap (r 4 + 8#64) 36 = keyAt m (r 4 + 8#64) 36 →
      readLE heap (r 4) 8 = readLE m (r 4) 8 →
      readLE heap (sp + 72#64) 8 = r 5 →
      readLE heap (sp + 64#64) 8 = sp + 48#64 →
      readLE heap (sp + 48#64) 8 = btcdAMD64CacheDeleteUnlockBase →
      readLE heap (sp + 56#64) 8 = p →
      readLE heap (sp + 128#64) 8 = p →
      readLE heap p 4 = 1#64 →
      q 4 = sp + 8#64 → q 14 = G.thread → Forward q → q 46 = 0#64 → q 47 = 0#64 →
      q 0 = BitVec.ofNat 64 i → q 1 = p →
      Leads G.p G.lib ⟨0x7bc979#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64CacheDeleteBase, r, f, m, fs⟩ ([(r 4 + 8#64, 48)] ++ ms) 0
          fun _ heap => ∃ ms', (∀ s ∈ ms', Fresh G.base m heap ms s) ∧
            (sliceView G.base.p V).holds heap p ms'
              (Function.update (sliceValue maps) (keyAt m (r 4 + 8#64) 36) none) n) := by
  induction j with
  | zero =>
    intro i q g heap cur eq now pool code body fresh len done todo key ret base pointer closure
      arg self taken q4 q14 forward' low' high' q0 q1
    obtain rfl : i = maps.length := by omega
    have count : readLE heap (p + 16#64) 8 = BitVec.ofNat 64 maps.length := len ▸ body.count
    have head : Shown (reads G.p) 8 (p + 8#64, 24) := body.seen
    have removed := sliceValue_removed (key := keyAt m (r 4 + 8#64) 36) maps cur len
      fun k h h' => done k h h' h'
    have off : Apart (p, 8) (sp, 80) := pool.away _ body.lock _ List.mem_cons_self
    have offHead : Apart (p + 8#64, 24) (sp, 80) := pool.away _ body.head _ List.mem_cons_self
    obtain ⟨now, last, -⟩ := now.pick pool body.lock (ks := sliceParts p a cur)
      (fun s mem => .tail _ mem) body.parts_clear
    have still := now.world.still
    have unlock : Canonical btcdAMD64CacheDeleteUnlockBase := by
      unfold Canonical btcdAMD64CacheDeleteUnlockBase
      decide
    xgo_run
    rw [ite_eq_right (Int.lt_irrefl _)]
    xgo_run
    xgo_keep last (leads_sliceDeleteUnlock (p := p) ?scode ?sready ?sowned ?sclosure ?sarg
      ?staken) with q' heap' released
    have up : sp + 80#64 = r 4 := by rw [top]; bv_omega
    have back : readLE heap' (sp + 80#64) 8 = readLE m (r 4) 8 := by
      rw [up]
      have stores : Changes [(sp, 80)] heap (Btcd.RiscV.storeLE 8
          (Btcd.RiscV.storeLE 1 heap (sp + 39#64) 0#64) sp 8112526#64) := by region
      have same : Same (r 4, 8) heap heap' := same_trans (same_off stores (by rw [top]; region))
        fun x hit => spares (r 4, 8) (by simp) x hit
          (outside_iff.mpr (List.forall_mem_singleton.mpr fun other => by
            have low : (x - p).toNat < 4 := other
            exact past x (show (x - p).toNat < 8 by omega) hit))
      exact (same.read fun _ hit => hit).trans ret
    have sound : Canonical (readLE heap' (sp + 80#64) 8) := by rw [back]; exact link
    have seen : Shown (reads G.p) 8 (sp + 80#64, 8) := by rw [up]; exact slot
    have next : sp + 88#64 = r 4 + 8#64 := by rw [top]; bv_omega
    xgo_run
    rw [next]
    xgo_return
    refine ⟨(p, 8) :: sliceParts p a cur, fun s mem => ?_, a, cur,
      { body.moved rules bytes with unlocked := released }, removed.symm⟩
    refine (fresh s mem).last (sp := sp) ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact now.held _ List.mem_cons_self
    · exact last.held s mem
  | succ j ih =>
    intro i q g heap cur eq now pool code body fresh len done todo key ret base pointer closure
      arg self taken q4 q14 forward' low' high' q0 q1
    have lt : i < maps.length := by omega
    have lt' : i < cur.length := len ▸ lt
    have count : readLE heap (p + 16#64) 8 = BitVec.ofNat 64 maps.length := len ▸ body.count
    have head : Shown (reads G.p) 8 (p + 8#64, 24) := body.seen
    have still := now.world.still
    have off : Apart (p, 8) (sp, 80) := pool.away _ body.lock _ List.mem_cons_self
    have offHead : Apart (p + 8#64, 24) (sp, 80) := pool.away _ body.head _ List.mem_cons_self
    have offCells : Apart (a, 8 * cur.length) (sp, 80) :=
      pool.away _ body.cells _ List.mem_cons_self
    have less : (BitVec.ofNat 64 i).toInt < (BitVec.ofNat 64 maps.length).toInt := by
      rw [toInt_small (by omega), toInt_small (by omega)]
      omega
    have shifted : readLE heap (p + 8#64) 8 + BitVec.ofNat 64 i <<< 3 =
        a + BitVec.ofNat 64 (8 * i) := by
      rw [body.array, index_eight]
    have cell : Shown (reads G.p) 8 (readLE heap (p + 8#64) 8 + BitVec.ofNat 64 i <<< 3, 8) := by
      rw [shifted]
      exact shown_word body.shown lt'
    have here : cur[i] ∈ cur := List.getElem_mem lt'
    have among : ∀ s ∈ cur[i].2.1, s ∈ (p, 8) :: sliceParts p a cur := fun _ own =>
      .tail _ (mem_sliceParts here own)
    have kept : ∀ mid, Changes [(sp, 80)] heap mid →
        readLE mid (readLE heap (p + 8#64) 8 + BitVec.ofNat 64 i <<< 3) 8 = cur[i].1 :=
      fun mid stores => by
        rw [shifted]
        refine ((pool.same (by region) stores _ body.cells).read fun x hit => ?_).trans
          (body.links i lt')
        have hit : (x - (a + BitVec.ofNat 64 (8 * i))).toNat < 8 := hit
        change (x - a).toNat < 8 * cur.length
        bv_omega
    have spot : sp + 88#64 = r 4 + 8#64 := by rw [top]; bv_omega
    have far : Away (r 4 + 8#64, 36) [(sp, 80)] := by rw [top]; region
    have keyed : ∀ mid, Changes [(sp, 80)] heap mid →
        keyAt mid (sp + 88#64) 36 = keyAt m (r 4 + 8#64) 36 := fun mid stores => by
      rw [spot]
      exact (key_same (same_off stores far)).trans key
    have pool_i := pool.sub among
    have pool_rest := pool.sub (sliceRest_parts (p := p) (a := a) (maps := cur) (i := i))
    xgo_run
    rw [ite_eq_left less]
    xgo_run
    rw [kept _ (by region)]
    refine leads_coinDelete (ms := cur[i].2.1) (ks := sliceRest p a cur i) (f := cur[i].2.2)
      (n := n) (b := keyAt m (r 4 + 8#64) 36) lib now pool_i pool_rest (body.alone lt') ?kmap
      ?ktype ?kstores ?klink ?khigh ?kclear ?kforward ?klow ?khigh_ ?ktop ?kthread ?kdeep ?ksub
      ?kuse ?kinner ?kown ?kshown ?kkey ?kfar fun q' g' heap' q4' same' forward'' was now
      still' spares' out frozen => ?_
    case klink =>
      simp only [readMemory, canonical_literal, Nat.reducePow, Nat.reduceLT]
    case kmap =>
      simp only [↓readPut]
      exact rules.same (body.each _ here) fun s own =>
        pool.same (by region) (by region : Changes [(sp, 80)] heap _) s (among s own)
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
    obtain ⟨others, same, ks, ⟨ours, away, new⟩, held'⟩ := out
    have slot48 : Shown (reads G.p) 8 (sp + 128#64, 8) := by
      rw [show sp + 128#64 = r 4 + 8#64 + 40#64 by rw [top]; bv_omega]
      region
    simp only [readMemory]
    xgo_run 0x99
    have holds : V.holds heap' cur[i].1 ks
        (Function.update cur[i].2.2 (keyAt m (r 4 + 8#64) 36) none) n := by
      simpa only [↓readPut, readKnown] using held'
    have keep : ∀ (a : Word) (k : Nat),
        Covered [(a, k)] [(sp, 80), (r 4 + 8#64, 48), (r 4, 8)] → Away (a, k) [(sp + 8#64, 24)] →
        readLE heap' a k = readLE (Btcd.RiscV.storeLE 8
          (Btcd.RiscV.storeLE 8 heap (sp + 40#64) (BitVec.ofNat 64 i)) sp 8112492#64) a k :=
      fun a k cover far => by
        have kept : Same (a, k) (Btcd.RiscV.storeLE 8
            (Btcd.RiscV.storeLE 8 heap (sp + 40#64) (BitVec.ofNat 64 i)) sp 8112492#64) heap' :=
          fun x hit => by
            obtain ⟨u, one, part⟩ := cover _ (.head _)
            exact spares' u one x (part x hit)
              (outside_iff.mpr fun v two other => far v two x hit other)
        exact kept.read fun _ hit => hit
    have self' : readLE heap' (sp + 128#64) 8 = p := by
      rw [show sp + 128#64 = r 4 + 8#64 + 40#64 by rw [top]; bv_omega,
        keep (r 4 + 8#64 + 40#64) 8 (by region) (by rw [top]; region),
        show r 4 + 8#64 + 40#64 = sp + 128#64 by rw [top]; bv_omega]
      try simp only [readMemory]
      try exact self
    refine ih (i + 1) _ _ heap' (cur.set i (cur[i].1, ks,
        Function.update cur[i].2.2 (keyAt m (r 4 + 8#64) 36) none)) (by omega) now
      ((ours.join others).sub (sliceParts_set lt')) ?ncode
      (body.replace rules lt' holds same away) ?nfresh (by rw [List.length_set]; exact len)
      ?ndone ?ntodo ?nkey ?nret ?nbase ?npointer ?nclosure ?narg ?nself ?ntaken ?n4 ?n14 ?nfw
      ?n46 ?n47 ?n0 ?n1
    case nret =>
      rw [keep (r 4) 8 (by region) (by rw [top]; region)]
      have stores : Changes [(sp, 80)] heap (Btcd.RiscV.storeLE 8
          (Btcd.RiscV.storeLE 8 heap (sp + 40#64) (BitVec.ofNat 64 i)) sp 8112492#64) := by
        region
      have far : Away (r 4, 8) [(sp, 80)] := by rw [top]; region
      exact ((same_off stores far).read fun _ hit => hit).trans ret
    case nbase =>
      rw [keep (sp + 72#64) 8 (by region) (by region)]
      try simp only [readMemory]
      try exact base
    case npointer =>
      rw [keep (sp + 64#64) 8 (by region) (by region)]
      simp only [readMemory]
      try exact pointer
    case nclosure =>
      rw [keep (sp + 48#64) 8 (by region) (by region)]
      simp only [readMemory]
      try exact closure
    case narg =>
      rw [keep (sp + 56#64) 8 (by region) (by region)]
      simp only [readMemory]
      try exact arg
    case nself => exact self'
    case ncode => assumption
    case nfresh =>
      intro s mem
      rcases List.mem_append.mp (sliceParts_set lt' s mem) with mem | mem
      · intro x hit
        obtain ⟨write, plain, live, was'⟩ := new s mem x hit
        refine ⟨write, plain, live, fun before => ?_⟩
        obtain ⟨o, one, inside⟩ := was' before
        exact (fresh o (among o one) x inside).2.2.2 before
      · exact (fresh s (sliceRest_parts s mem)).last (sp := sp) (others.held s mem)
    case ndone =>
      intro k h h' below
      by_cases eq : i = k
      · subst eq
        rw [List.getElem_set_self]
        exact congrArg (Function.update · (keyAt m (r 4 + 8#64) 36) none)
          (todo i lt' lt (Nat.le_refl _))
      · rw [List.getElem_set_of_ne eq]
        exact done k (by simpa using h) h' (by omega)
    case ntodo =>
      intro k h h' above
      rw [List.getElem_set_of_ne (show i ≠ k by omega)]
      exact todo k (by simpa using h) h' (by omega)
    case nkey =>
      have mid : Same (r 4 + 8#64, 36) heap heap' := fun x inside => by
        have inside' : (x - (r 4 + 8#64)).toNat < 36 := inside
        have stores : Changes [(sp, 80)] heap (Btcd.RiscV.storeLE 8
            (Btcd.RiscV.storeLE 8 heap (sp + 40#64) (BitVec.ofNat 64 i)) sp 8112492#64) := by
          region
        refine (spares' (r 4 + 8#64, 48) (.tail _ (.head _)) x
          (show (x - (r 4 + 8#64)).toNat < 48 by omega)
          (outside_iff.mpr fun u one other => ?_)).trans
          (same_off stores far x inside)
        have off' : Away (r 4 + 8#64, 36) [(sp + 8#64, 24)] := by rw [top]; region
        exact off' u one x inside other
      exact (key_same mid).trans key
    case ntaken =>
      refine ((same _ (.head _)).read fun x inside => ?_).trans taken
      have inside' : (x - p).toNat < 4 := inside
      change (x - p).toNat < 8
      omega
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
    case n1 =>
      simp only [↓readPut]
      exact self'

set_option maxRecDepth 65536 in
/-- `delete` removes the key on the stack from the map slice. -/
theorem leads_sliceDelete (lib : CoinMapDelete G V) (rules : CoinMapRules V)
    (code : Linked G.p BtcdCacheAMD64.image m)
    (map : (sliceView G.base.p V).holds m (r 0) ms f' n) (able : ∀ s ∈ ms, Able G.base S s)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (past : ∀ s ∈ ms, Away s [(r 4, 8)])
    (ready : Ready G S r m [(r 4 + 8#64, 48)] ms (G.deep + 128) 0) :
    Leads G.p G.lib ⟨btcdAMD64CacheDeleteBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CacheDeleteBase, r, f, m, fs⟩ ([(r 4 + 8#64, 48)] ++ ms) 0
        fun _ heap => ∃ ms', (∀ s ∈ ms', Fresh G.base m heap ms s) ∧
          (sliceView G.base.p V).holds heap (r 0) ms'
            (Function.update f' (keyAt m (r 4 + 8#64) 36) none) n) := by
  obtain ⟨a, maps, at_, rfl⟩ := map
  have pool := ready.pool (l := []) (hs := ms) able past (n := 80)
    (by omega) rfl
  have lock : Owned (reads G.p) (writes G.p) 8 (r 0, 8) := at_.owned
  have word := at_.unlocked
  have few := at_.few
  have head : Shown (reads G.p) 8 (r 0 + 8#64, 24) := at_.seen
  have sep : Apart (r 4 + 8#64, 48) (r 0, 8) := ready.separate.1 _ at_.lock
  xgo_start 72
  simp only [subLiteral, List.cons_append, List.nil_append] at pool
  have off : Apart (r 0, 8) (r 4 + 18446744073709551536#64, 80) :=
    pool.away _ at_.lock _ List.mem_cons_self
  have free : ∀ mid, Changes [(r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 48)] m mid →
      readLE mid (r 0) 4 = 0#64 :=
    fun mid stores => ((pool.same (by region) stores _ at_.lock).read (by region)).trans word
  replace now := now.widen (hs := ms)
  have narrow : Now G.base S ⟨r 4, [(r 4 + 8#64, 48)] ++ ms, 0, m⟩
      (r 4 + 18446744073709551536#64) (G.deep + 48)
      [(r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 48)]
      [(r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 48), (r 4, 8)] [] 0 m :=
    now.less (by region) (fun s mem => ⟨s, List.mem_append_left ms mem, fun _ hit => hit⟩)
      (by region) (le_refl _) (le_refl _)
  have stored : ∀ mid, Changes [(r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 48),
      (r 0, 8)] m mid → _ := fun mid stores => narrow.commit (hs := ms) pool (stores.mono (by
    intro s mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [at_.lock]))
  xgo_run 0x99
  refine leads_sliceDeleteEach (S := S) (a := a) (sp := r 4 + 18446744073709551536#64) lib rules
    rfl ?nlink ?nslot ?nthread ?nzero ?nzero' ?nunder ?nframe ?nargs ?nlock ?npast few maps.length
    0 _ _ _ maps (by omega) ?nnow ?npool ?ncode ?nbody ?nfresh rfl ?ndone ?ntodo ?nkey ?nret
    ?nbase ?npointer ?nclosure ?narg ?nself ?ntaken ?n4 ?n14 ?nfw ?n46 ?n47 ?n0 ?n1
  case nnow => exact (stored _ (by region)).1
  case npool =>
    exact ((stored _ (by region)).2).sub (ks := (r 0, 8) :: sliceParts (r 0) a maps)
      (List.forall_mem_cons.mpr ⟨at_.lock, at_.parts⟩)
  all_goals try simp only [↓readPut, readKnown]
  all_goals have alone : Apart (r 0, 8) (r 4, 8) := past _ at_.lock _ List.mem_cons_self
  case nlink => exact ready.link
  case nslot => exact ready.top
  case nunder => exact below
  case nframe => exact frame
  case nargs => exact spill
  case nlock => exact lock
  case npast => exact alone
  case ncode => assumption
  case nbody =>
    refine at_.toSliceBody.owns.moved rules fun s mem => ?_
    refine same_off (w := [(r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 48), (r 0, 8)]) ?_
      (List.forall_mem_cons.mpr ⟨pool.away _ (at_.parts s mem) _ List.mem_cons_self,
        List.forall_mem_cons.mpr ⟨pool.away _ (at_.parts s mem) _ (.tail _ List.mem_cons_self),
          List.forall_mem_singleton.mpr (at_.parts_clear s mem).symm⟩⟩)
    region
  case nfresh =>
    intro s mem x hit
    have among : s ∈ ms := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact at_.lock
      · exact at_.parts s mem
    refine ⟨(able s among x hit).1, (able s among x hit).2.1,
      ((stored _ ?changes).2.held s among x hit).live, fun _ => ⟨s, among, hit⟩⟩
    region
  case ndone => exact fun k _ _ below => absurd below (Nat.not_lt_zero k)
  case ntodo => exact fun _ _ _ _ => trivial
  case nkey =>
    refine key_same (same_off (w := [(r 4 + 18446744073709551536#64, 80), (r 0, 8),
      (r 4 + 48#64, 8)]) ?_ ?apart)
    · region
    · region
  case nret =>
    refine (same_off (w := [(r 4 + 18446744073709551536#64, 80), (r 0, 8), (r 4 + 48#64, 8)])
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
  case nself => simp only [readMemory]
  case ntaken =>
    simp only [readMemory]
    rfl
  case n4 => bv_omega
  case nfw =>
    simp only [Forward, ↓readPut]
    exact forward

end BtcLean.Impl.ISA.X86.Chain
