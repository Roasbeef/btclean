import BtcLean.Impl.ISA.BlockImages.BtcdCacheRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMapDelete
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceView
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.Go.TakeOne

/-!
  # Removing an outpoint from btcd's map slice on RV64

  `delete` takes the lock, removes the key from each map and frees the lock with a deferred
  call. The storage of the maps may change.

  Checked claims:
  * `leads_sliceDeleteUnlock`: the deferred call frees the lock.
  * `leads_sliceDelete`: after `(*mapSlice).delete` no map has the key, and all other keys
    keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {ms : List (Word × Nat)} {f : List (BitVec 8) → Option Word} {n : Nat}

set_option maxRecDepth 65536 in
/-- The deferred call of `delete` frees the lock. Its argument is in the closure at X26. -/
theorem leads_sliceDeleteUnlock {p : Word} (code : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(p, 4)] [(r 26 + 8#64, 8)] (G.deep + 24) 0)
    (lock : Owned G.p.readable G.p.writable 4 (p, 4))
    (closure : Shown G.p.readable 8 (r 26 + 8#64, 8))
    (arg : readLE m (r 26 + 8#64) 8 = p) (taken : readLE m p 4 = 1#64) :
    Leads G.p G.lib ⟨0x2f4798#64, r, m⟩
      (Returned G ⟨0x2f4798#64, r, m⟩ [(p, 4)] 0 fun _ heap => readLE heap p 4 = 0#64) := by
  go_start 24
  go_run
  go_return
  simp only [readMemory]
  decide

set_option maxRecDepth 65536 in
/-- The loop removes the key from the maps from the number `i` on. -/
private theorem leads_sliceDeleteEach (lib : CoinMapDelete G V) (rules : CoinMapRules V)
    {p a sp : Word} {maps : List SliceMapData}
    (top : sp = r 2 + 18446744073709551544#64) (link : (r 1).toNat % 2 = 0)
    (thread : r 27 = G.thread)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 72))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (lock : Owned G.p.readable G.p.writable 8 (p, 8)) (few : maps.length < 2 ^ 31) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory) (cur : List SliceMapData),
      i + j = maps.length →
      Now G S ⟨r 2, [(r 2 + 8#64, 48)] ++ ms, 0, m⟩ sp (G.deep + 56)
        [(sp, 72), (r 2 + 8#64, 48)] [(sp, 72), (r 2 + 8#64, 48)] [] 0 heap →
      Pool G S ⟨r 2, [(r 2 + 8#64, 48)] ++ ms, 0, m⟩ sp [(sp, 72), (r 2 + 8#64, 48)]
        ((p, 8) :: sliceParts p a cur) heap →
      Linked G.p BtcdCacheRV64.image heap → Linked G.p BtcdJumpsRV64.image heap →
      SliceBody G.p V heap p ((p, 8) :: sliceParts p a cur) n a cur →
      (∀ s ∈ (p, 8) :: sliceParts p a cur, Fresh G m heap ms s) →
      cur.length = maps.length →
      (∀ k (h : k < cur.length) (h' : k < maps.length), k < i →
        cur[k].2.2 = Function.update maps[k].2.2 (keyAt m (r 2 + 8#64) 36) none) →
      (∀ k (h : k < cur.length) (h' : k < maps.length), i ≤ k → cur[k].2.2 = maps[k].2.2) →
      keyAt heap (r 2 + 8#64) 36 = keyAt m (r 2 + 8#64) 36 →
      readLE heap sp 8 = r 1 →
      readLE heap (sp + 64#64) 8 = sp + 48#64 →
      readLE heap (sp + 48#64) 8 = 0x2f4798#64 →
      readLE heap (sp + 56#64) 8 = p →
      readLE heap (sp + 120#64) 8 = p →
      readLE heap p 4 = 1#64 →
      q 2 = sp → q 27 = G.thread → q 10 = p → q 5 = BitVec.ofNat 64 i →
      Leads G.p G.lib ⟨0x2f4764#64, q, heap⟩
        (Returned G ⟨btcdRV64CacheDeleteBase, r, m⟩ ([(r 2 + 8#64, 48)] ++ ms) 0 fun _ heap =>
          ∃ ms', (∀ s ∈ ms', Fresh G m heap ms s) ∧
            (sliceView G.p V).holds heap p ms'
              (Function.update (sliceValue maps) (keyAt m (r 2 + 8#64) 36) none) n) := by
  induction j with
  | zero =>
    intro i q heap cur eq now pool code jumps body fresh len done todo key back pointer closure
      arg self taken q2 q27 q10 q5
    obtain rfl : i = maps.length := by omega
    have count : readLE heap (p + 16#64) 8 = BitVec.ofNat 64 maps.length := len ▸ body.count
    have head := body.seen
    have removed := sliceValue_removed (key := keyAt m (r 2 + 8#64) 36) maps cur len
      fun k h h' => done k h h' h'
    have off : Apart (p, 8) (sp, 72) := pool.away _ body.lock _ List.mem_cons_self
    have offHead : Apart (p + 8#64, 24) (sp, 72) := pool.away _ body.head _ List.mem_cons_self
    obtain ⟨now, last, -⟩ := now.pick pool body.lock (ks := sliceParts p a cur)
      (fun s mem => .tail _ mem) body.parts_clear
    have still := now.world.still
    go_run
    rw [ite_eq_right (Int.lt_irrefl _)]
    go_run
    go_keep last (leads_sliceDeleteUnlock (p := p) ?scode ?sready ?sowned ?sclosure ?sarg
      ?staken) with q' heap' released
    case sarg => simp only [readMemory]
    case staken => simp only [readMemory]
    go_run
    refine now.back (by region) (by with_reducible assumption) rfl ?high ?goroutine ?_
    case high => simp only [↓readPut]; rw [top]; bv_omega
    case goroutine => simp only [↓readPut, readKnown]
    intro made
    refine ⟨(p, 8) :: sliceParts p a cur, fun s mem => ?_, a, cur,
      { body.moved rules bytes with unlocked := released }, removed.symm⟩
    refine (fresh s mem).last (sp := sp) ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact now.held _ List.mem_cons_self
    · exact last.held s mem
  | succ j ih =>
    intro i q heap cur eq now pool code jumps body fresh len done todo key back pointer closure
      arg self taken q2 q27 q10 q5
    have lt : i < maps.length := by omega
    have lt' : i < cur.length := len ▸ lt
    have count : readLE heap (p + 16#64) 8 = BitVec.ofNat 64 maps.length := len ▸ body.count
    have head := body.seen
    have still := now.world.still
    have off : Apart (p, 8) (sp, 72) := pool.away _ body.lock _ List.mem_cons_self
    have offHead : Apart (p + 8#64, 24) (sp, 72) := pool.away _ body.head _ List.mem_cons_self
    have offCells : Apart (a, 8 * cur.length) (sp, 72) :=
      pool.away _ body.cells _ List.mem_cons_self
    have less : (BitVec.ofNat 64 i).toInt < (BitVec.ofNat 64 maps.length).toInt := by
      rw [toInt_small (by omega), toInt_small (by omega)]
      omega
    have shifted : BitVec.ofNat 64 i <<< 3 + readLE heap (p + 8#64) 8 =
        a + BitVec.ofNat 64 (8 * i) := by
      rw [body.array, BitVec.add_comm, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow,
        BitVec.mul_comm]
      rfl
    have cell : Shown G.p.readable 8 (BitVec.ofNat 64 i <<< 3 + readLE heap (p + 8#64) 8, 8) := by
      rw [shifted]
      exact shown_word body.shown lt'
    have here : cur[i] ∈ cur := List.getElem_mem lt'
    have among : ∀ s ∈ cur[i].2.1, s ∈ (p, 8) :: sliceParts p a cur := fun _ own =>
      .tail _ (mem_sliceParts here own)
    have kept : ∀ mid, Changes [(sp, 72)] heap mid →
        readLE mid (BitVec.ofNat 64 i <<< 3 + readLE heap (p + 8#64) 8) 8 = cur[i].1 :=
      fun mid stores => by
        rw [shifted]
        refine ((pool.same (by region) stores _ body.cells).read fun x hit => ?_).trans
          (body.links i lt')
        have hit : (x - (a + BitVec.ofNat 64 (8 * i))).toNat < 8 := hit
        change (x - a).toNat < 8 * cur.length
        bv_omega
    have spot : sp + 80#64 = r 2 + 8#64 := by rw [top]; bv_omega
    have far : Away (r 2 + 8#64, 36) [(sp, 72)] := by rw [top]; region
    have keyed : ∀ mid, Changes [(sp, 72)] heap mid →
        keyAt mid (sp + 80#64) 36 = keyAt m (r 2 + 8#64) 36 := fun mid stores => by
      rw [spot]
      exact (key_same (same_off stores far)).trans key
    have slot : Shown G.p.readable 8 (sp + 120#64, 8) := by
      rw [show sp + 120#64 = r 2 + 8#64 + 40#64 by rw [top]; bv_omega]
      region
    have pool_i := pool.sub among
    have pool_rest := pool.sub (sliceRest_parts (p := p) (a := a) (maps := cur) (i := i))
    go_run
    rw [ite_eq_left less]
    go_run
    rw [kept _ (by region)]
    refine leads_coinDelete (ms := cur[i].2.1) (ks := sliceRest p a cur i) (f := cur[i].2.2)
      (n := n) (b := keyAt m (r 2 + 8#64) 36) lib now pool_i pool_rest (body.alone lt') ?kmap
      ?ktype ?kstores ?klink ?ktop ?kthread ?kdeep ?ksub ?kuse ?kinner ?kown ?kshown ?kkey ?kfar
      fun q' heap' q2' q27' was now still' spares' out frozen => ?_
    case kmap =>
      exact rules.same (body.each _ here) fun s own =>
        pool.same (by region) (by region : Changes [(sp, 72)] heap _) s (among s own)
    case kkey => exact keyed _ (by region)
    case kown =>
      simp only [↓readPut]
      rw [spot]
      region
    case kshown =>
      simp only [↓readPut]
      rw [spot]
      have bound : (r 2 + 8#64).toNat + 48 ≤ 2 ^ 64 := args.read.1
      exact ⟨Nat.mod_one _, show (r 2 + 8#64).toNat + 36 ≤ 2 ^ 64 by omega,
        fun j lt => args.read.2 j (show j < 48 by change j < 36 at lt; omega)⟩
    all_goals try simp only [↓readPut]
    all_goals first | exact q2 | exact q27 | omega | decide | region | skip
    rv_transport frozen
    obtain ⟨others, same, ks, ⟨ours, away, new⟩, held'⟩ := out
    go_run 140
    have holds : V.holds heap' cur[i].1 ks
        (Function.update cur[i].2.2 (keyAt m (r 2 + 8#64) 36) none) n := by
      simpa only [↓readPut, readKnown] using held'
    have mid : keyAt (Btcd.RiscV.storeLE 8 heap (sp + 40#64) (BitVec.ofNat 64 i)) (sp + 80#64) 36 =
        keyAt m (r 2 + 8#64) 36 := keyed _ (by region)
    rw [spot] at mid
    have clear : Away (r 2 + 8#64, 36) [(sp + 8#64, 24)] := by rw [top]; region
    have get (k : Nat) (h : k < (cur.set i (cur[i].1, ks,
          Function.update cur[i].2.2 (keyAt m (r 2 + 8#64) 36) none)).length) (ne : i ≠ k) :
        (cur.set i (cur[i].1, ks,
          Function.update cur[i].2.2 (keyAt m (r 2 + 8#64) 36) none))[k] =
          cur[k]'(by simpa using h) := List.getElem_set_of_ne ne _ h
    have self' : readLE heap' (sp + 120#64) 8 = p := by
      have clear' : Away (sp + 120#64, 8) [(sp + 8#64, 24)] := by region
      have kept' : Same (sp + 120#64, 8)
          (Btcd.RiscV.storeLE 8 heap (sp + 40#64) (BitVec.ofNat 64 i)) heap' := fun x inside => by
        have inside' : (x - (sp + 120#64)).toNat < 8 := inside
        refine spares' (r 2 + 8#64, 48) (.tail _ (.head _)) x
          (show (x - (r 2 + 8#64)).toNat < 48 from ?_)
          (outside_iff.mpr fun u one other => clear' u one x inside other)
        rw [top] at inside'
        bv_omega
      refine (kept'.read fun _ hit => hit).trans ?_
      simp only [readMemory]
      try exact self
    refine ih (i + 1) _ heap' (cur.set i (cur[i].1, ks,
        Function.update cur[i].2.2 (keyAt m (r 2 + 8#64) 36) none)) (by omega) now
      ((ours.join others).sub (sliceParts_set lt')) code jumps
      (body.replace rules lt' holds same away) ?nfresh (by rw [List.length_set]; exact len)
      ?ndone ?ntodo ?nkey ?nback ?npointer ?nclosure ?narg ?nself ?ntaken ?ntop ?nthread ?nat10
      ?nat5
    case nfresh =>
      intro s mem
      rcases List.mem_append.mp (sliceParts_set lt' s mem) with mem | mem
      · intro x hit
        obtain ⟨write, plain, live, was⟩ := new s mem x hit
        refine ⟨write, plain, live, fun before => ?_⟩
        obtain ⟨o, one, inside⟩ := was before
        exact (fresh o (among o one) x inside).2.2.2 before
      · exact (fresh s (sliceRest_parts s mem)).last (sp := sp) (others.held s mem)
    case ndone =>
      intro k h h' below
      by_cases eq : i = k
      · subst eq
        rw [List.getElem_set_self]
        exact congrArg (Function.update · (keyAt m (r 2 + 8#64) 36) none)
          (todo i lt' lt (Nat.le_refl _))
      · rw [get k h eq]
        exact done k (by simpa using h) h' (by omega)
    case ntodo =>
      intro k h h' above
      rw [get k h (by omega)]
      exact todo k (by simpa using h) h' (by omega)
    case nkey =>
      refine (key_same (a := r 2 + 8#64) (n := 36) fun x inside => ?_).trans mid
      have inside' : (x - (r 2 + 8#64)).toNat < 36 := inside
      exact spares' (r 2 + 8#64, 48) (.tail _ (.head _)) x
        (show (x - (r 2 + 8#64)).toNat < 48 by omega)
        (outside_iff.mpr fun u one other => clear u one x inside other)
    case ntaken =>
      refine ((same _ (.head _)).read fun x inside => ?_).trans taken
      have inside' : (x - p).toNat < 4 := inside
      change (x - p).toNat < 8
      omega
    case nback => simp only [readMemory]
    case npointer => simp only [readMemory]
    case nclosure => simp only [readMemory]
    case narg => simp only [readMemory]
    case nself => exact self'
    case ntop => simp only [↓readPut]
    case nthread => simp only [↓readPut]
    case nat10 =>
      simp only [↓readPut]
      exact self'
    case nat5 =>
      simp only [↓readPut]
      rw [BitVec.ofNat_add]

set_option maxRecDepth 65536 in
/-- `delete` removes the key on the stack from the map slice. -/
theorem leads_sliceDelete (lib : CoinMapDelete G V) (rules : CoinMapRules V)
    (code : Linked G.p BtcdCacheRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (map : (sliceView G.p V).holds m (r 10) ms f n) (able : ∀ s ∈ ms, Able G S s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (ready : Ready G S r m [(r 2 + 8#64, 48)] ms (G.deep + 128) 0) :
    Leads G.p G.lib ⟨btcdRV64CacheDeleteBase, r, m⟩
      (Returned G ⟨btcdRV64CacheDeleteBase, r, m⟩ ([(r 2 + 8#64, 48)] ++ ms) 0 fun _ heap =>
        ∃ ms', (∀ s ∈ ms', Fresh G m heap ms s) ∧
          (sliceView G.p V).holds heap (r 10) ms'
            (Function.update f (keyAt m (r 2 + 8#64) 36) none) n) := by
  obtain ⟨a, maps, at_, rfl⟩ := map
  have pool := ready.pool (l := []) (hs := ms) able (fun _ _ _ mem => nomatch mem) (n := 72)
    (by omega) rfl
  simp only [List.append_nil] at pool
  have lock := at_.owned
  have word := at_.unlocked
  have few := at_.few
  have head := at_.seen
  have sep : Apart (r 2 + 8#64, 48) (r 10, 8) := ready.separate.1 _ at_.lock
  go_start 72
  replace now := now.widen (hs := ms)
  have free : ∀ mid, Changes [(r 2 - 72#64, 72), (r 2 + 8#64, 48)] m mid →
      readLE mid (r 10) 4 = 0#64 :=
    fun mid stores => ((pool.same (by region) stores _ at_.lock).read (by region)).trans word
  go_run
  rw [ite_eq_left (by rw [free _ (by region)]; decide)]
  go_run 140
  simp only [subLiteral] at pool
  have far : Away (r 2 + 8#64, 36) [(r 2 + 18446744073709551544#64, 72), (r 10, 8)] := by
    region
  have narrow : Now G S ⟨r 2, [(r 2 + 8#64, 48)] ++ ms, 0, m⟩ (r 2 + 18446744073709551544#64)
      (G.deep + 56) [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 48)]
      [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 48)] [] 0 m :=
    now.less (by region) (fun s mem => ⟨s, List.mem_append_left ms mem, fun _ hit => hit⟩)
      (by region) (le_refl _) (le_refl _)
  have own := pool.sub (ks := (r 10, 8) :: sliceParts (r 10) a maps)
    (List.forall_mem_cons.mpr ⟨at_.lock, at_.parts⟩)
  have stored : ∀ mid, Changes [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 48),
      (r 10, 8)] m mid → _ := fun mid stores => narrow.commit (hs := ms) pool (stores.mono (by
    intro s mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [at_.lock]))
  refine leads_sliceDeleteEach (S := S) (a := a) (sp := r 2 + 18446744073709551544#64) lib rules rfl
    ?nlink
    ?nthread ?nframe ?nargs ?nlock few maps.length 0 _ _ maps (by omega) ?nnow ?npool
    ?ncode ?njumps ?nbody ?nfresh rfl ?ndone ?ntodo ?nkey ?nback ?npointer ?nclosure ?narg ?nself
    ?ntaken ?n2 ?n27 ?n10 ?n5
  case nnow => exact (stored _ (by region)).1
  case npool =>
    exact ((stored _ (by region)).2).sub (ks := (r 10, 8) :: sliceParts (r 10) a maps)
      (List.forall_mem_cons.mpr ⟨at_.lock, at_.parts⟩)
  all_goals try simp only [↓readPut, readKnown]
  all_goals have off : Apart (r 10, 8) (r 2 + 18446744073709551544#64, 72) :=
    pool.away _ at_.lock _ List.mem_cons_self
  all_goals have offHead : Apart (r 10 + 8#64, 24) (r 2 + 18446744073709551544#64, 72) :=
    pool.away _ at_.head _ List.mem_cons_self
  all_goals have past := at_.past
  case nlink => exact link
  case nframe => exact frame
  case nargs => exact spill
  case nlock => exact lock
  case ncode => assumption
  case njumps => assumption
  case nbody =>
    refine at_.toSliceBody.owns.moved rules fun s mem => ?_
    refine same_off (w := [(r 2 + 18446744073709551544#64, 72), (r 2 + 8#64, 48), (r 10, 8)]) ?_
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
    refine key_same (same_off (w := [(r 2 + 18446744073709551544#64, 72), (r 10, 8),
      (r 2 + 48#64, 8)]) ?_ ?apart)
    · region
    · region
  case nback => simp only [readMemory]
  case npointer =>
    simp only [readMemory]
    bv_omega
  case nclosure => simp only [readMemory]
  case narg => simp only [readMemory]
  case nself => simp only [readMemory]
  case ntaken =>
    simp only [readMemory]
    rfl

end BtcLean.Impl.ISA.RV64.Chain
