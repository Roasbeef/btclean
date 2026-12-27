import BtcLean.Impl.ISA.BlockImages.BtcdCoinsAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinAdd
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.Go.OutputAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse
import BtcLean.Impl.ISA.RV64.Chain.Go.TakeOne
import BtcLean.Impl.ISA.X86.Chain.BtcdScriptParses
import BtcLean.Impl.ISA.X86.Chain.Go.CoinMap
import BtcLean.Impl.ISA.X86.Chain.Go.IndexAt
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.OutPointCopy
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.Go.Weaken

/-!
  # Adding one output to a coin view of btcd on x86-64

  Checked claims:
  * `leads_coinAdd`: `(*UtxoViewpoint).addTxOut` adds the output to the view or leaves it out.
  * `leads_addOne`: the same with one list of ranges.
  * `leads_callAdd`: a call of this function.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation CoinEntryAt CoinMapView CoinsAt CoinsIn Constant
  Fresh Given Held Now OutputAt Pool
  keyAt key_same same_all same_trans spendKey)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {f : List (BitVec 8) → Option Word} {t : CoinTable} {n height : Nat} {p : Word}
  {ms es : List (Word × Nat)} {o : OutPoint} {out : TxOut} {base : Bool}
  {g g₀ : Flags} {fs : Word}

/-- The frame of `addTxOut` for a caller with the stack pointer `x`. -/
abbrev viewAddFrame (x : Word) : Word × Nat := (x + 18446744073709551528#64, 88)

/-- The other ranges that `addTxOut` uses, apart from the entries and the map. -/
abbrev viewAddHolds (x v : Word) : List (Word × Nat) :=
  [viewAddFrame x, (x + 8#64, 64), (x, 8), (v, 8)]

/-- A height that the program keeps in a register of 32 bits. -/
theorem height_low (low : height < 2 ^ 31) : BitVec.setWidth 64
    (BitVec.setWidth 32 (BitVec.ofNat 64 height)) = BitVec.ofNat 64 height := by
  apply BitVec.eq_of_toNat_eq
  simp
  omega

/-- The same after a store of four bytes. -/
theorem height_kept (low : height < 2 ^ 31) : BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 height)) >>> 0)) =
      BitVec.ofNat 64 height := by
  rw [height_low low]
  exact RV64.Chain.height_stored low

set_option maxRecDepth 65536 in
/-- The view has an entry at `a`, and the function fills it in. -/
theorem leads_coinFill {u q : Nat → Word} {start heap : Memory} {a : Word} {cost k : Nat}
    {hs ws new : List (Word × Nat)} {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (code : Linked G.p BtcdCoinsAMD64.image heap)
    (ready : Ready G S u start [(u 4 + 8#64, 64)] [(u 0, 8)] (G.deep + 488) cost)
    (mid : Midway G 80 u start q heap)
    (now : Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551528#64) (G.deep + 400)
      [(a, 40), viewAddFrame (u 4), (u 4 + 8#64, 64)]
      ((a, 40) :: viewAddHolds (u 4) (u 0)) new k heap)
    (pool : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551528#64)
      ((a, 40) :: viewAddHolds (u 4) (u 0)) hs heap)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 64))
    (near : Away (a, 40) (viewAddHolds (u 4) (u 0)))
    (cells : Owned (reads G.p) (writes G.p) 8 (a, 40)) (some : a ≠ 0#64)
    (stored : readLE heap (u 4 + 56#64) 8 = u 3) (output : OutputAt G.base S (u 3) out)
    (first : readLE heap (u 4 + 64#64) 1 = if base then 1#64 else 0#64)
    (at_ : readLE heap (u 4 + 68#64) 4 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (at2 : q 2 = a)
    (finish : ∀ v last, (∀ s ∈ hs, Same s heap last) →
      CoinEntryAt G.base S last a ⟨⟨out, height, base⟩, false, true, true⟩ →
      (∀ s ∈ (a, 40) :: hs, Held G.base (u 4 + 18446744073709551528#64) last s) → claim v last) :
    Leads G.p G.lib ⟨0x7bf846#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CoinAddBase, u, g₀, start, fs⟩ ws cost claim) := by
  obtain ⟨shown, own, value, slice, text⟩ := output
  replace shown : Shown (reads G.p) 8 _ := shown
  obtain ⟨cap, space, roomy, big⟩ := slice.room
  have len := slice.len
  simp only [BitVec.add_assoc, addLiterals] at len space
  have barrier := rt.flag
  delta viewAddHolds viewAddFrame at *
  xgo_resume 80
  xgo_run
  xgo_meet_keep pool 0x7bf881 [2 ↦ a, 0] with v heap
  have after {last : Memory} (stores : Changes [(a, 40)] heap last) :
      ∀ s ∈ (a, 40) :: hs, Held G.base (u 4 + 18446744073709551528#64) last s := fun s mem => by
    obtain ⟨now, pool⟩ := now.commit pool (stores.mono (by simp))
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ now.held _ (.head _)) (pool.held s)
  cases base
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at first
    xgo_run
    xgo_return
    refine finish _ _
      (fun s mem => same_trans (bytes s mem) (pool.same (w := [(a, 40)]) ?_ ?_ s mem))
      ⟨some, cells, ?_, ?_, ?_, ⟨cap, ?_, roomy, big⟩, ?_, low, ?_⟩ (after ?_)
    · xgo_side
    · xgo_side
    · simp only [readMemory]
    · simp only [readMemory]
      exact text
    · simp only [readMemory]
    · simp only [readMemory]
    · simp only [readMemory]
      exact height_kept low
    · simp only [readMemory]
      rfl
    · region

set_option maxRecDepth 65536 in
/-- The view is at RAX and the output at RBX. RCX says whether the transaction is a coinbase, and
RDI has the height. The outpoint is on the stack. -/
theorem leads_coinAdd (rt : Runtime G) (tokens : TokenLibrary G) (table : OpcodeRecords G S)
    (lib : CoinMapLibrary G V) (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (sigs : Linked G.p BtcdSigOpsAMD64.image m) (scripts : Linked G.p BtcdScriptAMD64.image m)
    (code : Linked G.p BtcdCoinsAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 64)] ([(r 0, 8)] ++ (ms ++ es)) (G.deep + 488)
      (3 * G.fee + V.total n))
    (able : ∀ s ∈ ms ++ es, Able G.base S s) (apart : ∀ s ∈ ms ++ es, Away s [(r 4, 8), (r 0, 8)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 64))
    (view : Shown (reads G.p) 8 (r 0, 8)) (map : readLE m (r 0) 8 = p)
    (coins : CoinsAt G.base S V m p ms es f t n) (output : OutputAt G.base S (r 3) out)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (first : (r 1).setWidth 8 = if base then 1#8 else 0#8)
    (at_ : r 7 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (key : keyAt m (r 4 + 8#64) 36 = spendKey o) :
    Leads G.p G.lib ⟨btcdAMD64CoinAddBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CoinAddBase, r, g, m, fs⟩ ([(r 4 + 8#64, 64)] ++ (ms ++ es))
        (3 * G.fee + V.total n) fun _ heap => ∃ ms' es' f',
          CoinsAt G.base S V heap p ms' es' f' (t.put o ⟨out, height, base⟩) (n + 1) ∧
          (∀ s ∈ ms', Fresh G.base m heap ms s) ∧ ∀ s ∈ es', Fresh G.base m heap es s) := by
  have pool := ready.pool able apart (n := 88) (by omega) rfl
  have ready' := ready.known
  clear ready able apart
  xgo_start 80
  replace now := now.widen (hs := ms ++ es)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  obtain ⟨shown, own, value, slice, text⟩ := output
  replace shown : Shown (reads G.p) 8 _ := shown
  obtain ⟨cap, space, roomy, big⟩ := slice.room
  have len := slice.len
  simp only [BitVec.add_assoc, addLiterals] at len space
  xgo_run
  xgo_keep pool leads_unspendable rt tokens table sigs with q heap judged
  replace coins := coins.same lib (fun s mem => bytes s (List.mem_append_left _ mem))
    fun s mem => bytes s (List.mem_append_right _ mem)
  replace key : keyAt heap (r 4 + 8#64) 36 = spendKey o := (key_same (by region)).trans key
  clear bytes
  unfold CoinTable.put
  dsimp only
  xgo_run
  by_cases away_ : leftOut out.scriptPubKey.code.val
  · rw [ite_eq_left away_] at judged ⊢
    rw [judged, ite_eq_right (by decide)]
    xgo_run
    xgo_return
    have ⟨own, own'⟩ := pool.split
    exact ⟨ms, es, f, coins.grow lib (Nat.le_succ n), own.fresh _, own'.fresh _⟩
  rw [ite_eq_right away_] at judged ⊢
  rw [judged, ite_eq_left rfl]
  xgo_run
  refine leads_coinFind lib now pool (f := f) (n := n) (b := spendKey o) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_1 =>
    refine lib.same coins.map (pool.split.1.same
      (w := [viewAddFrame (r 4), (r 4 + 8#64, 64)]) ?_ ?_) <;> xgo_side
  case refine_18 =>
    simp only [↓readPut]
    refine .trans ?_ key
    copy_outpoint
  case refine_20 =>
    xgo_next q heap ⟨pool, bytes, slot, found⟩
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
      xgo_run
      rw [ite_eq_right (found ▸ some_), ← found]
      generalize readLE heap (q 0) 8 = a at *
      have beside := coins.beside mem
      obtain ⟨now, rest, near⟩ := now.pick pool (List.mem_append_right ms mem)
        (ks := ms ++ es.erase (a, 40)) (fun s one => (List.mem_append.mp one).elim
          (List.mem_append_left _) fun one => List.mem_append_right _ (List.mem_of_mem_erase one))
        fun s one => (List.mem_append.mp one).elim
          (fun one => (coins.far s one _ mem).symm) (beside s)
      refine leads_coinFill (base := base) rt code ready' (by xgo_midway) now rest args near
        here.cells some_ ?_ ⟨shown, own, value, slice, text⟩ ?_ ?_ low ?_
        fun v last same here' held => ?_
      case refine_5 =>
        have ⟨own, own'⟩ := pool.split
        refine ⟨ms, es, f, (coins.replace lib there here' (fun s one => same s
          (List.mem_append_left _ one)) fun s one => same s (List.mem_append_right _ one)).grow
            lib (Nat.le_succ n), fun s one => (own.fresh m s one).last
              (held s (.tail _ (List.mem_append_left _ one))), fun s one => ?_⟩
        refine (own'.fresh m s one).last (held s ?_)
        by_cases eq : s = (a, 40)
        · exact eq ▸ .head _
        · exact .tail _ (List.mem_append_right _ ((List.mem_erase_of_ne eq).mpr one))
      case refine_2 =>
        simp only [readMemory, first]
        cases base <;> rfl
      case refine_3 =>
        simp only [readMemory]
        exact height_kept low
      all_goals first | simp only [readMemory] | xgo_side
    | none =>
      rw [entry] at look
      dsimp only at look
      have size : readLE S.start 0xa59500#64 8 = 40#64 := type.read 0 8 40 (by decide)
      have own_ : Within S.I (0xa59500#64, 48) := type.own
      have was := pool
      have able := now.able
      xgo_run
      rw [ite_eq_left look]
      xgo_run
      xgo_keep pool rt.newObject S _ _ _ _ 40 8 with y heap ⟨made, cells, zeros⟩
      replace pool := pool.cons_stores was able (by region) made
      replace coins := coins.same lib (fun s mem => bytes s (List.mem_append_left _ mem))
        fun s mem => bytes s (List.mem_append_right _ mem)
      clear bytes was able
      xgo_run
      refine leads_coinAssign lib now pool.split.1 pool.split.2 coins.far (f := f) (n := n)
        (b := spendKey o) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      case refine_21 =>
        xgo_next q heap ⟨pool, bytes, rest, ⟨own, near, freshes⟩, apart, slot, nodes⟩
        obtain ⟨now, pools, place⟩ := now.pick (own.join pool) (.head _) (ks := rest ++ es)
          (fun s mem => .tail _ mem) fun s mem => (List.mem_append.mp mem).elim (apart s)
            (near _ (.head _) s)
        have stay := bytes
        clear own pool bytes
        have barrier := rt.flag
        xgo_run
        xgo_meet_keep pools 0x7bf843 [2 ↦ y 0, 0] with v heap
        xgo_run 230
        have store : Changes [(q 0, 8)] heap (Btcd.RiscV.storeLE 8 heap (q 0) (y 0)) := by
          region
        have kept := same_all bytes (pools.same (by region) store)
        obtain ⟨now, pools⟩ := now.commit pools (store.mono (by simp))
        obtain ⟨now, pools⟩ := now.unpick pools place
        refine leads_coinFill (base := base) rt code ready' (by xgo_midway) now pools args ?_
          cells (made.ne_zero (by decide)) ?_ ⟨shown, own, value, slice, text⟩ ?_ ?_ low ?_
          fun x last same here' held => ?_
        case refine_6 =>
          have part (s : Word × Nat) (one : s ∈ rest) : s ∈ rest ++ es := List.mem_append_left _ one
          have part' (s : Word × Nat) (one : s ∈ es) : s ∈ rest ++ es := List.mem_append_right _ one
          have far (s : Word × Nat) (one : s ∈ (q 0, 8) :: (rest ++ es)) : Apart s (y 0, 40) :=
            pools.away s one _ (.head _)
          have through (s : Word × Nat) (one : s ∈ rest ++ es) :=
            same_trans (kept s one) (same s (.tail _ one))
          refine ⟨(q 0, 8) :: rest, (y 0, 40) :: es, _, coins.add
            (fun s one => same_trans (stay s one) (through s (part' s one)))
            (nodes last (y 0) (fun s one => through s (part s one)) ?_) here'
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
        case refine_3 =>
          simp only [readMemory, first]
          cases base <;> rfl
        case refine_4 =>
          simp only [readMemory]
          exact height_kept low
        all_goals first | simp only [readMemory] | xgo_side
      case refine_1 =>
        refine lib.same coins.map (pool.split.1.same
          (w := [(r 4 + 18446744073709551528#64, 88)]) ?_ ?_) <;> xgo_side
      case refine_19 =>
        simpa only [↓readPut, readKnown] using (key_same (by region)).trans key
      all_goals xgo_side
  all_goals xgo_side

/-- The same with one list of ranges for the map and the entries. -/
theorem leads_addOne {cs : List (Word × Nat)} (rt : Runtime G) (tokens : TokenLibrary G)
    (table : OpcodeRecords G S) (lib : CoinMapLibrary G V)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (sigs : Linked G.p BtcdSigOpsAMD64.image m) (scripts : Linked G.p BtcdScriptAMD64.image m)
    (code : Linked G.p BtcdCoinsAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 64)] ([(r 0, 8)] ++ cs) (G.deep + 488)
      (3 * G.fee + V.total n))
    (able : ∀ s ∈ cs, Able G.base S s) (apart : ∀ s ∈ cs, Away s [(r 4, 8), (r 0, 8)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 64))
    (view : Shown (reads G.p) 8 (r 0, 8)) (map : readLE m (r 0) 8 = p)
    (coins : CoinsIn G.base S V m p cs t n) (output : OutputAt G.base S (r 3) out)
    (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (first : (r 1).setWidth 8 = if base then 1#8 else 0#8)
    (at_ : r 7 = BitVec.ofNat 64 height) (low : height < 2 ^ 31)
    (key : keyAt m (r 4 + 8#64) 36 = spendKey o) :
    Leads G.p G.lib ⟨btcdAMD64CoinAddBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CoinAddBase, r, g, m, fs⟩ ([(r 4 + 8#64, 64)] ++ cs)
        (3 * G.fee + V.total n) fun _ heap => ∃ cs',
          CoinsIn G.base S V heap p cs' (t.put o ⟨out, height, base⟩) (n + 1) ∧
          ∀ s ∈ cs', Fresh G.base m heap cs s) := by
  obtain ⟨ms, es, f, rfl, coins⟩ := coins
  refine (leads_coinAdd rt tokens table lib type sigs scripts code ready able apart
    args view map coins output small first at_ low key).mono fun t back => back.imp
      fun q heap ⟨ms', es', f', coins, one, two⟩ => ⟨ms' ++ es', ⟨ms', es', f', rfl, coins⟩, ?_⟩
  exact fun s mem => (List.mem_append.mp mem).elim (fun mem => (one s mem).more (by simp))
    fun mem => (two s mem).more (by simp)

/-- A call of `addTxOut`. The ranges `ks` stay as they are. -/
theorem leads_callAdd {A : Activation} {sp v b : Word} {depth k : Nat} {m' : Memory}
    {w l new cs ks : List (Word × Nat)} {post : State → Prop} (rt : Runtime G)
    (tokens : TokenLibrary G) (table : OpcodeRecords G S) (lib : CoinMapLibrary G V)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l cs m)
    (other : Pool G.base S A sp l ks m) (far : ∀ s ∈ cs, Away s ks)
   
    (sigs : Linked G.p BtcdSigOpsAMD64.image m') (scripts : Linked G.p BtcdScriptAMD64.image m')
    (code : Linked G.p BtcdCoinsAMD64.image m') (coins : CoinsIn G.base S V m' p cs t n)
    (output : OutputAt G.base S b out) (small : out.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 64)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (at10 : r 0 = v)
    (at11 : r 3 = b) (first : (r 1).setWidth 8 = if base then 1#8 else 0#8)
    (at_ : r 7 = BitVec.ofNat 64 height) (key : keyAt m' (sp + 8#64) 36 = spendKey o)
    (deep : G.deep + 488 ≤ depth) (sub : Covered [(sp + 8#64, 64)] w)
    (use : Covered [(sp + 8#64, 64)] l) (inner : Covered w l) (own : Covered [(v, 8)] l)
    (own' : Covered [(sp, 8)] l)
    (cheap : 3 * G.fee + V.total n ≤ k) (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 64))
    (view : Shown (reads G.p) 8 (v, 8)) (map : readLE m' v 8 = p)
    (off : Away (sp + 8#64, 64) [(v, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - (3 * G.fee + V.total n)) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 64)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ cs',
        CoinsIn G.base S V heap p cs' (t.put o ⟨out, height, base⟩) (n + 1) ∧
          Pool G.base S A sp l cs' heap ∧ (∀ s ∈ cs', Away s ks) ∧
          ∀ s ∈ cs', Fresh G.base A.mem heap cs s) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CoinAddBase, r, g, m', fs⟩ post := by
  subst top at10 at11
  have ready := ready_pool now pool stores link high clear forward low_zero high_zero rfl
    thread sub use own deep cheap
    ⟨by simpa using off, trivial⟩
  have wide : Covered [(r 4, 8), (r 0, 8)] l := fun s mem =>
    (List.mem_cons.mp mem).elim (fun eq => own' s (by simp [eq])) (own s)
  refine leads_renew (rs := [(r 4 + 8#64, 64)]) now pool other far
    (leads_addOne rt tokens table lib type sigs scripts code ready pool.able
      (pool.less wide).away args view map coins output small first at_ low key)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, cs', coins, fresh⟩ := out
  exact next q g heap top same forward was after still spares
    ⟨other, bytes, cs', coins, renew _ fresh⟩ frozen

end BtcLean.Impl.ISA.X86.Chain
