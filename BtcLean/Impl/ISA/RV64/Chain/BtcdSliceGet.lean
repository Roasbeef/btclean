import BtcLean.Impl.ISA.BlockImages.BtcdCacheRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMap
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceView
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.Go.TakeOne

/-!
  # The lookup in btcd's map slice on RV64

  `sliceView` shows a map slice as one map. `get` takes the lock, asks each map for the
  key and frees the lock with a deferred call.

  Checked claims:
  * `leads_sliceGetUnlock`: the deferred call frees the lock.
  * `leads_sliceGet`: `(*mapSlice).get` returns the value of the key in the first map that
    has it, and whether one does.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {ms : List (Word × Nat)} {f : List (BitVec 8) → Option Word} {n : Nat}

set_option maxRecDepth 65536 in
/-- The deferred call of `get` frees the lock. Its argument is in the closure at X26. -/
theorem leads_sliceGetUnlock {p : Word} (code : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(p, 4)] [(r 26 + 8#64, 8)] (G.deep + 24) 0)
    (lock : Owned G.p.readable G.p.writable 4 (p, 4))
    (closure : Shown G.p.readable 8 (r 26 + 8#64, 8))
    (arg : readLE m (r 26 + 8#64) 8 = p) (taken : readLE m p 4 = 1#64) :
    Leads G.p G.lib ⟨0x2ef428#64, r, m⟩
      (Returned G ⟨0x2ef428#64, r, m⟩ [(p, 4)] 0 fun _ heap => readLE heap p 4 = 0#64) := by
  go_start 24
  go_run
  go_return
  simp only [readMemory]
  decide

set_option maxRecDepth 65536 in
/-- The loop asks the maps from the number `i` on. -/
private theorem leads_sliceEach (lib : CoinMapLibrary G V) {p a sp : Word}
    {maps : List SliceMapData} (at_ : SliceAt G.p V m p ms n a maps)
    (top : sp = r 2 + 18446744073709551520#64) (link : (r 1).toNat % 2 = 0)
    (thread : r 27 = G.thread) (frame : Owned G.p.readable G.p.writable 8 (sp, 96))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48)) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory), i + j = maps.length →
      Now G S ⟨r 2, [(r 2 + 8#64, 48)] ++ ms, 0, m⟩ sp (G.deep + 32)
        [(sp, 96), (r 2 + 8#64, 48)] [(sp, 96), (r 2 + 8#64, 48)] [] 0 heap →
      Pool G S ⟨r 2, [(r 2 + 8#64, 48)] ++ ms, 0, m⟩ sp [(sp, 96), (r 2 + 8#64, 48)] ms heap →
      Linked G.p BtcdCacheRV64.image heap → Linked G.p BtcdJumpsRV64.image heap →
      (∀ x ∈ maps.take i, x.2.2 (keyAt m (r 2 + 8#64) 36) = none) →
      keyAt heap (r 2 + 8#64) 36 = keyAt m (r 2 + 8#64) 36 →
      readLE heap sp 8 = r 1 →
      readLE heap (sp + 88#64) 8 = sp + 72#64 →
      readLE heap (sp + 72#64) 8 = 0x2ef428#64 →
      readLE heap (sp + 80#64) 8 = p →
      readLE heap (sp + 48#64) 8 = BitVec.ofNat 64 maps.length →
      readLE heap p 4 = 1#64 →
      (∀ s ∈ sliceParts p a maps, Same s m heap) →
      q 2 = sp → q 27 = G.thread → q 5 = a + BitVec.ofNat 64 (8 * i) →
      q 6 = BitVec.ofNat 64 maps.length → q 7 = BitVec.ofNat 64 i →
      Leads G.p G.lib ⟨0x2ef3a6#64, q, heap⟩
        (Returned G ⟨btcdRV64CacheGetBase, r, m⟩ ([(r 2 + 8#64, 48)] ++ ms) 0 fun q heap =>
          (sliceView G.p V).holds heap p ms (sliceValue maps) n ∧
            q 10 = (sliceValue maps (keyAt m (r 2 + 8#64) 36)).getD 0#64 ∧
            q 11 = if (sliceValue maps (keyAt m (r 2 + 8#64) 36)).isSome then 1#64
              else 0#64) := by
  induction j with
  | zero =>
    intro i q heap eq now pool code jumps none_ key back pointer closure arg count taken same q2 q27
      q5 q6 q7
    obtain rfl : i = maps.length := by omega
    have few := at_.few
    have lock := at_.owned
    have off : Apart (p, 8) (sp, 96) := pool.away _ at_.lock _ List.mem_cons_self
    obtain ⟨now, pool', -⟩ := now.pick pool at_.lock (ks := sliceParts p a maps) at_.parts
      at_.parts_clear
    have still := now.world.still
    go_run
    rw [ite_eq_left (le_refl _)]
    go_run
    go_keep pool' (leads_sliceGetUnlock (p := p) ?code ?ready ?owned ?closure ?arg ?taken)
      with q' heap' freed
    case arg => simp only [readMemory]
    case taken => simp only [readMemory]
    go_run
    refine now.back (by region) (by with_reducible assumption) rfl ?high ?goroutine ?_
    case high => simp only [↓readPut]; rw [top]; bv_omega
    case goroutine => simp only [↓readPut, readKnown]
    intro made
    simp only [↓readPut]
    have absent : sliceValue maps (keyAt m (r 2 + 8#64) 36) = none := by
      rw [List.take_length] at none_
      exact List.findSome?_eq_none_iff.mpr none_
    rw [absent]
    exact ⟨⟨a, maps, at_.moved lib.toCoinMapRules freed
      (fun s mem => same_trans (same s mem) (bytes s mem)), rfl⟩, rfl, rfl⟩
  | succ j ih =>
    intro i q heap eq now pool code jumps none_ key back pointer closure arg count taken same q2 q27
      q5 q6 q7
    have lt : i < maps.length := by omega
    have few := at_.few
    have mem : maps[i] ∈ maps := List.getElem_mem lt
    have still := now.world.still
    have both := (pool.sub (ks := maps[i].2.1) (at_.among _ mem)).join pool
    have more : ¬(BitVec.ofNat 64 maps.length).toInt ≤ (BitVec.ofNat 64 i).toInt := by
      rw [toInt_small (by omega), toInt_small (by omega)]
      omega
    have link' : readLE heap (a + BitVec.ofNat 64 (8 * i)) 8 = maps[i].1 :=
      (((same _ (.tail _ (.head _))).read fun x hit => by
        have hit : (x - (a + BitVec.ofNat 64 (8 * i))).toNat < 8 := hit
        change (x - a).toNat < 8 * maps.length
        bv_omega)).trans (at_.links i lt)
    have cell := shown_word at_.shown lt
    have kept : ∀ mid, Changes [(sp, 96)] heap mid →
        readLE mid (a + BitVec.ofNat 64 (8 * i)) 8 = maps[i].1 := fun mid stores =>
      ((pool.same (by region) stores _ at_.cells).read fun x hit => by
        have hit : (x - (a + BitVec.ofNat 64 (8 * i))).toNat < 8 := hit
        change (x - a).toNat < 8 * maps.length
        bv_omega).trans link'
    have spot : sp + 104#64 = r 2 + 8#64 := by rw [top]; bv_omega
    have far : Away (r 2 + 8#64, 36) [(sp, 96)] := by rw [top]; region
    have keyed : ∀ mid, Changes [(sp, 96)] heap mid →
        keyAt mid (sp + 104#64) 36 = keyAt m (r 2 + 8#64) 36 := fun mid stores => by
      rw [spot]
      exact (key_same (same_off stores far)).trans key
    go_run
    rw [ite_eq_right more]
    go_run
    rw [kept _ (by region)]
    refine leads_coinHas (ms := maps[i].2.1) (f := maps[i].2.2) (n := n)
      (b := keyAt m (r 2 + 8#64) 36) lib now both ?kmap ?ktype ?kstores ?klink ?ktop ?kthread
      ?kdeep ?ksub ?kuse ?kinner ?kown ?kshown ?kkey ?kfar
      fun q' heap' q2' q27' was now still' spares' out frozen => ?_
    rotate_right
    · rv_transport frozen
      obtain ⟨both', bytes, shown', value, found⟩ := out
      simp only [↓readPut]
      go_run
      cases hit : maps[i].2.2 (keyAt m (r 2 + 8#64) 36) with
      | none =>
        rw [hit] at found
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left (by decide)]
        go_run 134
        have mid : keyAt (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 heap (sp + 40#64)
            (BitVec.ofNat 64 i)) (sp + 64#64) (a + BitVec.ofNat 64 (8 * i))) (sp + 104#64) 36 =
              keyAt m (r 2 + 8#64) 36 := keyed _ (by region)
        rw [spot] at mid
        have clear : Away (r 2 + 8#64, 36) [(sp + 8#64, 24)] := by rw [top]; region
        refine ih (i + 1) _ heap' (by omega) now (both'.sub fun s h => List.mem_append_right _ h)
          code jumps ?nabsent ?nkey ?nback ?npointer ?nclosure ?narg ?ncount ?ntaken ?nparts
          ?ntop ?nthread ?nat5 ?nat6 ?nat7
        case nabsent =>
          intro x mem'
          rw [List.take_add_one, List.getElem?_eq_getElem lt] at mem'
          rcases List.mem_append.mp mem' with mem' | mem'
          · exact none_ x mem'
          · obtain rfl : x = maps[i] := by simpa using mem'
            exact hit
        case nkey =>
          refine (key_same (a := r 2 + 8#64) (n := 36) fun x inside => ?_).trans mid
          have inside' : (x - (r 2 + 8#64)).toNat < 36 := inside
          exact spares' (r 2 + 8#64, 48) (.tail _ (.head _)) x
            (show (x - (r 2 + 8#64)).toNat < 48 by omega)
            (outside_iff.mpr fun u one other => clear u one x inside other)
        case nparts =>
          exact fun s own => same_trans (same s own)
            (bytes s (List.mem_append_right _ (at_.parts s own)))
        case ntaken =>
          refine ((bytes _ (List.mem_append_right _ at_.lock)).read fun x inside => ?_).trans taken
          have inside' : (x - p).toNat < 4 := inside
          change (x - p).toNat < 8
          omega
        case ntop => simp only [↓readPut]
        case nthread => simp only [↓readPut]
        case nat5 =>
          simp only [↓readPut]
          rw [Nat.mul_add, BitVec.ofNat_add]
        case nat6 => simp only [↓readPut]
        case nat7 =>
          simp only [↓readPut]
          rw [BitVec.ofNat_add]
        case nback => simp only [readMemory]
        case npointer =>
    simp only [readMemory]
        case nclosure => simp only [readMemory]
        case narg => simp only [readMemory]
        case ncount => simp only [readMemory]
      | some v =>
        rw [hit] at found value
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some] at found value
        have answer := sliceValue_at lt none_ hit
        have first : ∀ s ∈ sliceParts p a maps, Same s m heap' := fun s own =>
          same_trans (same s own) (bytes s (List.mem_append_right _ (at_.parts s own)))
        have locked : readLE heap' p 4 = 1#64 := by
          refine ((bytes _ (List.mem_append_right _ at_.lock)).read fun x inside => ?_).trans taken
          have inside' : (x - p).toNat < 4 := inside
          change (x - p).toNat < 8
          omega
        have lock := at_.owned
        have pool'' := both'.sub (ks := ms) fun s h => List.mem_append_right _ h
        have off : Apart (p, 8) (sp, 96) := pool''.away _ at_.lock _ List.mem_cons_self
        obtain ⟨now, last, -⟩ := now.pick pool'' at_.lock (ks := sliceParts p a maps) at_.parts
          at_.parts_clear
        rw [ite_eq_right (by simp)]
        go_run
        go_keep last (leads_sliceGetUnlock (p := p) ?scode ?sready ?sowned ?sclosure ?sarg
          ?staken) with q'' heap'' released
        case sarg => simp only [readMemory]
        case staken => simp only [readMemory]
        go_run
        refine now.back (by region) (by with_reducible assumption) rfl ?high ?goroutine ?_
        case high => simp only [↓readPut]; rw [top]; bv_omega
        case goroutine => simp only [↓readPut, readKnown]
        intro made
        simp only [↓readPut]
        rw [answer]
        exact ⟨⟨a, maps, at_.moved lib.toCoinMapRules released
          (fun s own => same_trans (first s own) (bytes s own)), rfl⟩, rfl, rfl⟩
    case kmap =>
      exact lib.same (at_.each _ mem) fun s own => same_trans (same s (mem_sliceParts mem own))
        (pool.same (by region) (by region : Changes [(sp, 96)] heap _) s (at_.among _ mem s own))
    all_goals try simp only [↓readPut]
    all_goals first | exact q2 | exact q27 | omega | decide | region | skip
    case kkey => exact keyed _ (by region)
    case kown =>
      rw [spot]
      region
    case kshown =>
      rw [spot]
      have bound : (r 2 + 8#64).toNat + 48 ≤ 2 ^ 64 := args.read.1
      exact ⟨Nat.mod_one _, show (r 2 + 8#64).toNat + 36 ≤ 2 ^ 64 by omega,
        fun j lt => args.read.2 j (show j < 48 by change j < 36 at lt; omega)⟩

set_option maxRecDepth 65536 in
/-- `get` returns the value of the key on the stack, and whether a map has it. -/
theorem leads_sliceGet (lib : CoinMapLibrary G V) (code : Linked G.p BtcdCacheRV64.image m)
    (jumps : Linked G.p BtcdJumpsRV64.image m)
    (map : (sliceView G.p V).holds m (r 10) ms f n) (able : ∀ s ∈ ms, Able G S s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (ready : Ready G S r m [(r 2 + 8#64, 48)] ms (G.deep + 128) 0) :
    Leads G.p G.lib ⟨btcdRV64CacheGetBase, r, m⟩
      (Returned G ⟨btcdRV64CacheGetBase, r, m⟩ ([(r 2 + 8#64, 48)] ++ ms) 0 fun q heap =>
        (sliceView G.p V).holds heap (r 10) ms f n ∧
          q 10 = (f (keyAt m (r 2 + 8#64) 36)).getD 0#64 ∧
          q 11 = if (f (keyAt m (r 2 + 8#64) 36)).isSome then 1#64 else 0#64) := by
  obtain ⟨a, maps, at_, rfl⟩ := map
  have pool := ready.pool (l := []) (hs := ms) able (fun _ _ _ mem => nomatch mem) (n := 96)
    (by omega) rfl
  simp only [List.append_nil] at pool
  have lock := at_.owned
  have word := at_.unlocked
  have array := at_.array
  have count := at_.count
  have few := at_.few
  have cells := at_.shown
  have head := at_.seen
  have sep : Apart (r 2 + 8#64, 48) (r 10, 8) := ready.separate.1 _ at_.lock
  go_start 96
  replace now := now.widen (hs := ms)
  have free : ∀ mid, Changes [(r 2 - 96#64, 96)] m mid →
      readLE mid (r 10) 4 = 0#64 := fun mid stores =>
    ((pool.same (by region) stores _ at_.lock).read (by region)).trans word
  go_run
  rw [ite_eq_left (by rw [free _ (by region)]; decide)]
  go_run 134
  simp only [subLiteral] at pool
  have far : Away (r 2 + 8#64, 36) [(r 2 + 18446744073709551520#64, 96), (r 10, 8)] := by
    region
  have narrow : Now G S ⟨r 2, [(r 2 + 8#64, 48)] ++ ms, 0, m⟩ (r 2 + 18446744073709551520#64)
      (G.deep + 32) [(r 2 + 18446744073709551520#64, 96), (r 2 + 8#64, 48)]
      [(r 2 + 18446744073709551520#64, 96), (r 2 + 8#64, 48)] [] 0 m :=
    now.less (by region) (fun s mem => ⟨s, List.mem_append_left ms mem, fun _ hit => hit⟩)
      (by region) (le_refl _) (le_refl _)
  have stored : ∀ mid, Changes [(r 2 + 18446744073709551520#64, 96), (r 2 + 8#64, 48), (r 10, 8)]
      m mid → _ := fun mid stores => narrow.commit (hs := ms) pool (stores.mono (by
    intro s mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [at_.lock]))
  refine leads_sliceEach (S := S) (sp := r 2 + 18446744073709551520#64) lib at_ rfl ?nlink ?nthread
    ?nframe ?nargs maps.length 0 _ _ (by omega) ?nnow ?npool ?ncode ?njumps ?nabsent ?nkey
    ?nback ?npointer ?nclosure ?narg ?ncount ?ntaken ?nparts ?n2 ?n27 ?n5 ?n6 ?n7
  case nnow => exact (stored _ (by region)).1
  case npool => exact (stored _ (by region)).2
  all_goals have off : Apart (r 10, 8) (r 2 + 18446744073709551520#64, 96) :=
    pool.away _ at_.lock _ List.mem_cons_self
  all_goals have offHead : Apart (r 10 + 8#64, 24) (r 2 + 18446744073709551520#64, 96) :=
    pool.away _ at_.head _ List.mem_cons_self
  all_goals have past := at_.past
  case nlink => exact link
  case nframe => exact frame
  case nargs => exact spill
  case ncode => assumption
  case njumps => assumption
  case nabsent => simp
  case nkey =>
    refine key_same (same_off (w := [(r 2 + 18446744073709551520#64, 96), (r 10, 8)]) ?_ far)
    region
  case nback => simp only [readMemory]
  case npointer =>
    simp only [readMemory]
    bv_omega
  case nclosure => simp only [readMemory]
  case narg => simp only [readMemory]
  case ncount => simp only [readMemory]
  case ntaken =>
    simp only [readMemory]
    rfl
  case nparts =>
    intro s own
    refine same_off (w := [(r 2 + 18446744073709551520#64, 96), (r 10, 8)]) ?_
      (List.forall_mem_cons.mpr ⟨pool.away _ (at_.parts s own) _ List.mem_cons_self,
        List.forall_mem_singleton.mpr (at_.parts_clear s own).symm⟩)
    region
  case nthread => simp only [thread]
  case n2 => simp only [↓readPut]
  case n27 => simp only [↓readPut]
  case n5 =>
    simp only [↓readPut, readMemory]
    exact (BitVec.add_zero _).symm
  case n6 => simp only [↓readPut, readMemory]
  case n7 => simp only [↓readPut]

end BtcLean.Impl.ISA.RV64.Chain
