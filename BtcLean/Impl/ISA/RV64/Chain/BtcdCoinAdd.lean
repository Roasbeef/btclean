import BtcLean.Impl.ISA.BlockImages.BtcdCoinsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdScriptParses
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.OutputAt
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse
import BtcLean.Impl.ISA.RV64.Chain.Go.TakeOne

/-!
  # Adding one output to a coin view of btcd on RV64

  Checked claims:
  * `leads_coinAdd`: `(*UtxoViewpoint).addTxOut` adds the output to the view or leaves it out.
  * `leads_addOne`: the same with one list of ranges.
  * `leads_callAdd`: a call of this function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n height : Nat} {p : Word}
  {ms es : List (Word × Nat)} {o : OutPoint} {out : TxOut} {base : Bool}

/-- The frame of `addTxOut` for a caller with the stack pointer `x`. -/
abbrev viewAddFrame (x : Word) : Word × Nat := (x + 18446744073709551536#64, 80)

/-- The other ranges that `addTxOut` uses, apart from the entries and the map. -/
abbrev viewAddHolds (x v : Word) : List (Word × Nat) := [viewAddFrame x, (x + 8#64, 64), (v, 8)]

/-- The low byte of a register that the program has stored. -/
theorem flag_stored (x : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 0)) = x &&& 255#64 := by bv_decide

/-- A height that the program has stored in four bytes. -/
theorem height_stored (low : height < 2 ^ 31) : BitVec.setWidth 64
    (BitVec.setWidth 32 (BitVec.ofNat 64 height >>> 0)) = BitVec.ofNat 64 height := by
  apply BitVec.eq_of_toNat_eq
  simp
  omega

set_option maxRecDepth 65536 in
/-- The view has an entry at `a`, and the function fills it in. -/
theorem leads_coinFill {u q : Nat → Word} {start heap : Memory} {a : Word} {cost k : Nat}
    {hs ws new : List (Word × Nat)} {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdCoinsRV64.image heap)
    (now : Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551536#64) (G.deep + 368)
      [(a, 40), viewAddFrame (u 2), (u 2 + 8#64, 64)]
      ((a, 40) :: viewAddHolds (u 2) (u 10)) new k heap)
    (pool : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551536#64)
      ((a, 40) :: viewAddHolds (u 2) (u 10)) hs heap)
    (frame : Owned G.p.readable G.p.writable 8 (viewAddFrame (u 2)))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 64))
    (_ : Away (viewAddFrame (u 2)) [(u 2 + 8#64, 64), (u 10, 8)])
    (near : Away (a, 40) (viewAddHolds (u 2) (u 10)))
    (cells : Owned G.p.readable G.p.writable 8 (a, 40)) (some : a ≠ 0#64)
    (back : readLE heap (u 2 + 18446744073709551536#64) 8 = u 1) (link : (u 1).toNat % 2 = 0)
    (thread : u 27 = G.thread) (saved : readLE heap (u 2 + 56#64) 8 = u 11)
    (output : OutputAt G S (u 11) out)
    (first : readLE heap (u 2 + 64#64) 1 = if base then 1#64 else 0#64)
    (at_ : readLE heap (u 2 + 68#64) 4 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (top : q 2 = u 2 + 18446744073709551536#64) (thread' : q 27 = G.thread) (at5 : q 5 = a)
    (finish : ∀ v last, (∀ s ∈ hs, Same s heap last) →
      CoinEntryAt G S last a ⟨⟨out, height, base⟩, false, true, true⟩ →
      (∀ s ∈ (a, 40) :: hs, Held G (u 2 + 18446744073709551536#64) last s) → claim v last) :
    Leads G.p G.lib ⟨0x2f7918#64, q, heap⟩
      (Returned G ⟨btcdRV64CoinAddBase, u, start⟩ ws cost claim) := by
  obtain ⟨shown, own, value, slice, text⟩ := output
  obtain ⟨cap, space, roomy, big⟩ := slice.room
  have len := slice.len
  simp only [BitVec.add_assoc, addLiterals] at len space
  have barrier := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  delta viewAddHolds viewAddFrame at *
  go_run
  go_meet_keep pool 0x2f7952 [5 ↦ a, 6] with v heap
  have after {last : Memory} (stores : Changes [(a, 40)] heap last) :
      ∀ s ∈ (a, 40) :: hs, Held G (u 2 + 18446744073709551536#64) last s := fun s mem => by
    obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ now.held _ (.head _)) (pool.held s)
  cases base
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at first
    go_run
    go_return
    refine finish _ _
      (fun s mem => same_trans (bytes s mem) (pool.same (w := [(a, 40)]) ?_ ?_ s mem))
      ⟨some, cells, ?_, ?_, ?_, ⟨cap, ?_, roomy, big⟩, ?_, low, ?_⟩ (after ?_)
    · go_side
    · go_side
    · simp only [readMemory]
    · simp only [readMemory]
      exact text
    · simp only [readMemory]
    · simp only [readMemory]
    · simp only [readMemory]
      rw [← at_]
      exact half_copied _ _
    · simp only [readMemory]
      rfl
    · region

set_option maxRecDepth 65536 in
/-- The view is at X10 and the output at X11. X12 says whether the transaction is a coinbase, and
X13 has the height. The outpoint is on the stack. -/
theorem leads_coinAdd (rt : Runtime G) (tokens : TokenLibrary G) (table : OpcodeRecords G S)
    (lib : CoinMapLibrary G V) (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (reads : Linked G.p BtcdIndexRV64.image m)
    (sigs : Linked G.p BtcdSigOpsRV64.image m) (scripts : Linked G.p BtcdScriptRV64.image m)
    (code : Linked G.p BtcdCoinsRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 64)] ([(r 10, 8)] ++ (ms ++ es)) (G.deep + 448)
      (3 * G.fee + V.total n))
    (able : ∀ s ∈ ms ++ es, Able G S s) (apart : ∀ s ∈ ms ++ es, Away s [(r 10, 8)])
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 64))
    (view : Shown G.p.readable 8 (r 10, 8)) (map : readLE m (r 10) 8 = p)
    (coins : CoinsAt G S V m p ms es f t n) (output : OutputAt G S (r 11) out)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (first : r 12 &&& 255#64 = if base then 1#64 else 0#64)
    (at_ : r 13 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (key : keyAt m (r 2 + 8#64) 36 = spendKey o) :
    Leads G.p G.lib ⟨btcdRV64CoinAddBase, r, m⟩
      (Returned G ⟨btcdRV64CoinAddBase, r, m⟩ ([(r 2 + 8#64, 64)] ++ (ms ++ es))
        (3 * G.fee + V.total n) fun _ heap => ∃ ms' es' f',
          CoinsAt G S V heap p ms' es' f' (t.put o ⟨out, height, base⟩) (n + 1) ∧
          (∀ s ∈ ms', Fresh G m heap ms s) ∧ ∀ s ∈ es', Fresh G m heap es s) := by
  have pool := ready.pool able apart (n := 80) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  go_start 80
  replace now := now.widen (hs := ms ++ es)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  obtain ⟨shown, own, value, slice, text⟩ := output
  obtain ⟨cap, space, roomy, big⟩ := slice.room
  have len := slice.len
  simp only [BitVec.add_assoc, addLiterals] at len space
  go_run
  go_keep pool leads_unspendable rt tokens table jumps sigs with q heap judged
  replace coins := coins.same lib (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 2 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes
  unfold CoinTable.put
  dsimp only
  by_cases away_ : leftOut out.scriptPubKey.code.val
  · rw [ite_eq_left away_] at judged ⊢
    go_run
    go_return
    have ⟨own, own'⟩ := pool.split
    exact ⟨ms, es, f, coins.grow lib (Nat.le_succ n), own.fresh _, own'.fresh _⟩
  rw [ite_eq_right away_] at judged ⊢
  go_run
  refine leads_coinFind lib now pool (f := f) (n := n) (b := spendKey o) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    refine lib.same coins.map (pool.split.1.same
      (w := [(r 2 + 18446744073709551536#64, 80), (r 2 + 8#64, 64)]) ?_ ?_) <;> go_side
  case refine_13 =>
    simp only [↓readPut]
    refine .trans (keyAt_copy (copy_halves (n := 9) fun k lt => ?_)) key
    interval_cases k <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory] <;>
      exact half_copied _ _
  case refine_15 =>
    go_next q heap ⟨pool, bytes, slot, found⟩
    replace coins := coins.same lib (fun s mem => bytes s (List.mem_append_left _ mem))
      fun s mem => bytes s (List.mem_append_right _ mem)
    clear bytes
    have look := coins.look o
    cases entry : t.entry o with
    | some e =>
      rw [entry] at look
      obtain ⟨mem, there, here⟩ := look
      rw [← found] at mem there here
      have some_ := here.some
      go_run
      rw [ite_eq_right (found ▸ some_), ← found]
      generalize readLE heap (q 10) 8 = a at *
      have beside := coins.beside mem
      obtain ⟨now, rest, near⟩ := now.pick pool (List.mem_append_right ms mem)
        (ks := ms ++ es.erase (a, 40)) (fun s one => (List.mem_append.mp one).elim
          (List.mem_append_left _) fun one => List.mem_append_right _ (List.mem_of_mem_erase one))
        fun s one => (List.mem_append.mp one).elim
          (fun one => (coins.far s one _ mem).symm) (beside s)
      refine leads_coinFill (base := base) rt jumps code now rest frame args away near
        here.cells some_ ?_ link thread ?_ ⟨shown, own, value, slice, text⟩ ?_ ?_ low ?_ ?_ ?_
        fun v last same here' held => ?_
      case refine_8 =>
        have ⟨own, own'⟩ := pool.split
        refine ⟨ms, es, f, (coins.replace lib there here' (fun s one => same s
          (List.mem_append_left _ one)) fun s one => same s (List.mem_append_right _ one)).grow
            lib (Nat.le_succ n), fun s one => (own.fresh m s one).last
              (held s (.tail _ (List.mem_append_left _ one))), fun s one => ?_⟩
        refine (own'.fresh m s one).last (held s ?_)
        by_cases eq : s = (a, 40)
        · exact eq ▸ .head _
        · exact .tail _ (List.mem_append_right _ ((List.mem_erase_of_ne eq).mpr one))
      case refine_3 =>
        simp only [readMemory, ← first]
        exact flag_stored _
      case refine_4 =>
        simp only [readMemory]
        exact height_stored low
      all_goals first | simp only [readMemory] | go_side
    | none =>
      rw [entry] at look
      dsimp only at look
      have size : readLE S.start 0x543160#64 8 = 40#64 := type.read 0 8 40 (by decide)
      have own_ : Within S.I (0x543160#64, 48) := type.own
      have was := pool
      have able := now.able
      go_run
      rw [ite_eq_left look]
      go_run
      go_keep pool rt.newObject S _ _ 40 8 with y heap ⟨made, cells, zeros⟩
      replace pool := pool.cons_stores was able (by region) made
      replace coins := coins.same lib (fun s mem => bytes s (List.mem_append_left _ mem))
        fun s mem => bytes s (List.mem_append_right _ mem)
      clear bytes was able
      go_run
      refine leads_coinAssign lib now pool.split.1 pool.split.2 coins.far (f := f) (n := n)
        (b := spendKey o) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_16 =>
        go_next q heap ⟨pool, bytes, rest, ⟨own, near, freshes⟩, apart, slot, nodes⟩
        obtain ⟨now, pools, place⟩ := now.pick (own.join pool) (.head _) (ks := rest ++ es)
          (fun s mem => .tail _ mem) fun s mem => (List.mem_append.mp mem).elim (apart s)
            (near _ (.head _) s)
        have stay := bytes
        clear own pool bytes
        have barrier := rt.flag
        go_run
        go_meet_keep pools 0x2f7912 [6 ↦ y 10, 10] with v heap
        go_run 0x100
        have store : Changes [(q 10, 8)] heap (Btcd.RiscV.storeLE 8 heap (q 10) (y 10)) := by
          region
        have kept := same_all bytes (pools.same (by region) store)
        obtain ⟨now, pools⟩ := now.commit pools (store.mono (by simp))
        obtain ⟨now, pools⟩ := now.unpick pools place
        refine leads_coinFill (base := base) rt jumps code now pools frame args away ?_ cells
          (made.ne_zero (by decide)) ?_ link thread ?_ ⟨shown, own, value, slice, text⟩ ?_ ?_ low
          ?_ ?_ ?_ fun x last same here' held => ?_
        case refine_9 =>
          have part (s : Word × Nat) (one : s ∈ rest) : s ∈ rest ++ es := List.mem_append_left _ one
          have part' (s : Word × Nat) (one : s ∈ es) : s ∈ rest ++ es := List.mem_append_right _ one
          have far (s : Word × Nat) (one : s ∈ (q 10, 8) :: (rest ++ es)) : Apart s (y 10, 40) :=
            pools.away s one _ (.head _)
          have through (s : Word × Nat) (one : s ∈ rest ++ es) :=
            same_trans (kept s one) (same s (.tail _ one))
          refine ⟨(q 10, 8) :: rest, (y 10, 40) :: es, _, coins.add
            (fun s one => same_trans (stay s one) (through s (part' s one)))
            (nodes last (y 10) (fun s one => through s (part s one)) ?_) here'
            (fun s one => (far s (.tail _ (part' s one))).symm) ?_,
            List.forall_mem_cons.mpr ⟨?_, fun s one => ?_⟩,
            List.forall_mem_cons.mpr ⟨?_, fun s one => ?_⟩⟩
          · exact ((same _ (.head _)).read .refl).trans (by simp only [readMemory])
          · refine List.forall_mem_cons.mpr ⟨away_cons (far _ (.head _)) (near _ (.head _)),
              fun s one => away_cons (far s (.tail _ (part s one))) (near s (.tail _ one))⟩
          · exact (freshes _ (.head _)).last (held _ (by simp))
          · exact (freshes s (.tail _ one)).last (held s (.tail _ (.tail _ (part s one))))
          · exact (Fresh.more (now.made _ (.head _)) (by simp)).last (held _ (.head _))
          · exact ((pools.sub fun s one => .tail _ (part' s one)).fresh m s one).last
              (held s (.tail _ (.tail _ (part' s one))))
        case refine_4 =>
          simp only [readMemory, ← first]
          exact flag_stored _
        case refine_5 =>
          simp only [readMemory]
          exact height_stored low
        all_goals first | simp only [readMemory] | go_side
      case refine_1 =>
        refine lib.same coins.map (pool.split.1.same
          (w := [(r 2 + 18446744073709551536#64, 80)]) ?_ ?_) <;> go_side
      case refine_14 =>
        simpa only [↓readPut, readKnown] using (key_same (by region)).trans key
      all_goals go_side
  all_goals go_side

/-- The same with one list of ranges for the map and the entries. -/
theorem leads_addOne {cs : List (Word × Nat)} (rt : Runtime G) (tokens : TokenLibrary G)
    (table : OpcodeRecords G S) (lib : CoinMapLibrary G V)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (reads : Linked G.p BtcdIndexRV64.image m)
    (sigs : Linked G.p BtcdSigOpsRV64.image m) (scripts : Linked G.p BtcdScriptRV64.image m)
    (code : Linked G.p BtcdCoinsRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 64)] ([(r 10, 8)] ++ cs) (G.deep + 448)
      (3 * G.fee + V.total n))
    (able : ∀ s ∈ cs, Able G S s) (apart : ∀ s ∈ cs, Away s [(r 10, 8)])
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 64))
    (view : Shown G.p.readable 8 (r 10, 8)) (map : readLE m (r 10) 8 = p)
    (coins : CoinsIn G S V m p cs t n) (output : OutputAt G S (r 11) out)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (first : r 12 &&& 255#64 = if base then 1#64 else 0#64)
    (at_ : r 13 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (key : keyAt m (r 2 + 8#64) 36 = spendKey o) :
    Leads G.p G.lib ⟨btcdRV64CoinAddBase, r, m⟩
      (Returned G ⟨btcdRV64CoinAddBase, r, m⟩ ([(r 2 + 8#64, 64)] ++ cs)
        (3 * G.fee + V.total n) fun _ heap => ∃ cs',
          CoinsIn G S V heap p cs' (t.put o ⟨out, height, base⟩) (n + 1) ∧
          ∀ s ∈ cs', Fresh G m heap cs s) := by
  obtain ⟨ms, es, f, rfl, coins⟩ := coins
  refine (leads_coinAdd rt tokens table lib type jumps reads sigs scripts code ready able apart
    args view map coins output small first at_ low key).mono fun t back => back.imp
      fun q heap ⟨ms', es', f', coins, one, two⟩ => ⟨ms' ++ es', ⟨ms', es', f', rfl, coins⟩, ?_⟩
  exact fun s mem => (List.mem_append.mp mem).elim (fun mem => (one s mem).more (by simp))
    fun mem => (two s mem).more (by simp)

/-- A call of `addTxOut`. The ranges `ks` stay as they are. -/
theorem leads_callAdd {A : Activation} {sp v b : Word} {depth k : Nat} {m' : Memory}
    {w l new cs ks : List (Word × Nat)} {post : Btcd.RiscV.State → Prop} (rt : Runtime G)
    (tokens : TokenLibrary G) (table : OpcodeRecords G S) (lib : CoinMapLibrary G V)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l cs m)
    (other : Pool G S A sp l ks m) (far : ∀ s ∈ cs, Away s ks)
    (jumps : Linked G.p BtcdJumpsRV64.image m') (reads : Linked G.p BtcdIndexRV64.image m')
    (sigs : Linked G.p BtcdSigOpsRV64.image m') (scripts : Linked G.p BtcdScriptRV64.image m')
    (code : Linked G.p BtcdCoinsRV64.image m') (coins : CoinsIn G S V m' p cs t n)
    (output : OutputAt G S b out) (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread) (at10 : r 10 = v)
    (at11 : r 11 = b) (first : r 12 &&& 255#64 = if base then 1#64 else 0#64)
    (at_ : r 13 = BitVec.ofNat 64 height) (key : keyAt m' (sp + 8#64) 36 = spendKey o)
    (deep : G.deep + 448 ≤ depth) (sub : Covered [(sp + 8#64, 64)] w)
    (use : Covered [(sp + 8#64, 64)] l) (inner : Covered w l) (own : Covered [(v, 8)] l)
    (cheap : 3 * G.fee + V.total n ≤ k) (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 64))
    (view : Shown G.p.readable 8 (v, 8)) (map : readLE m' v 8 = p)
    (off : Away (sp + 8#64, 64) [(v, 8)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - (3 * G.fee + V.total n)) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 64)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ cs',
        CoinsIn G S V heap p cs' (t.put o ⟨out, height, base⟩) (n + 1) ∧
          Pool G S A sp l cs' heap ∧ (∀ s ∈ cs', Away s ks) ∧
          ∀ s ∈ cs', Fresh G A.mem heap cs s) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CoinAddBase, r, m'⟩ post := by
  subst top at10 at11
  have ready := now.ready_pool pool stores link rfl thread sub use own deep cheap
    ⟨by simpa using off, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 64)]) now pool other far
    (leads_addOne rt tokens table lib type jumps reads sigs scripts code ready pool.able
      (fun s mem q one x hit other' => ?_) args view map coins output small first at_ low key)
    stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  · obtain ⟨u, two, part⟩ := own q one
    exact pool.away s mem u two x hit (part x other')
  · obtain ⟨renew, other, same, cs', coins, fresh⟩ := out
    exact next q heap top thread was after still spares ⟨other, same, cs', coins, renew _ fresh⟩
      frozen

end BtcLean.Impl.ISA.RV64.Chain
