import BtcLean.Impl.ISA.RV64.Chain.Go.Pool
import BtcLean.Impl.ISA.X86.Chain.Go.SetLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # Sets during the run of a Go function on x86-64

  A set can own any number of tables on the heap. They stay in a `Pool` during
  the run of a function. The tactic `xgo_next` names the state behind a call
  whose rule has been applied by hand.

  Checked claims:
  * `pool_map`: a store outside the ranges of a set keeps the set.
  * `leads_pool`: a call that does not know the pool keeps it.
  * `leads_find` and `leads_insert`: the calls for a set.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Given Activation SetView Pool Now Held Able Separate keyAt Fresh)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {V : SetView} {sp pc fs : Word}
  {depth k cost n g e c N : Nat} {w l new hs ps rs : List (Word × Nat)} {m m' : Memory}
  {r : Nat → Word} {f : Flags} {post : State → Prop} {out : (Nat → Word) → Memory → Prop}
  {K : Finset (List (BitVec 8))} {b : List (BitVec 8)}

private theorem covered_left (h : Covered rs w) : Covered rs (w ++ hs) := fun r mem => by
  obtain ⟨q, one, part⟩ := h r mem
  exact ⟨q, List.mem_append_left _ one, part⟩

private theorem changes_left (h : Changes w m m') : Changes (w ++ hs) m m' :=
  h.mono fun _ => List.mem_append_left _

/-- A store in the known ranges does not change the map. -/
theorem pool_map {t p : Word} {l₂ : List (Word × Nat)} (h : Pool G.base S A sp l hs m)
    (lib : SetLibrary G V) (map : V.holds t m p (ps ++ hs) K c) (sub : Covered l₂ l)
    (stores : Changes l₂ m m') (far : ∀ q ∈ l₂, Away q ps) :
    V.holds t m' p (ps ++ hs) K c := by
  refine lib.same map fun s mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact fun x hit => stores x (outside_iff.mpr fun q one other => far q one s mem x other hit)
  · exact h.same sub stores s mem

/-- A call that does not know the pool keeps its bytes. -/
theorem leads_pool (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l hs m)
    (call : Leads G.p G.lib ⟨pc, r, f, m', fs⟩ (Returned G ⟨pc, r, f, m', fs⟩ rs cost out))
    (stores : Changes w m m') (top : r 4 = sp) (sub : Covered rs w) (use : Covered rs l)
    (cheap : cost ≤ k)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' → Now G.base S A sp depth w l new (k - cost) heap →
      Still S.I S.start heap → Spares l rs m' heap →
      Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Same s m' heap) ∧ out q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  refine leads_go (now.with_pool pool) call (changes_left stores) top (covered_left sub)
    cheap fun q g heap top same forward was now still spares out frozen => ?_
  refine next q g heap top same forward was.drop_pool now.drop_pool still
    (fun r mem => spares r (List.mem_append_left _ mem))
    ⟨now.pool pool.away, fun s mem x hit => ?_, out⟩ frozen
  refine spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u one other => ?_)
  obtain ⟨v, two, part⟩ := use u one
  exact pool.away s mem v two x hit (part x other)

/-- `mapaccess2` looks for a key. The set lies in the known ranges `ps` and in
the pool. The key is an input or lies in a known range. Its bytes are `b`. -/
theorem leads_find (lib : SetLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (type : (r 0, n, g) ∈ setTypes)
    (map : V.holds (r 0) m' (r 3) (ps ++ hs) K c) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth) (clear : Away (sp, 8) [(sp + 8#64, 24)])
    (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (own : Covered ps l) (key : Held G.base sp m (r 1, n))
    (bytes : keyAt m' (r 1) n = b) (shown : Shown (reads G.p) 1 (r 1, n))
    (far : Away (sp + 8#64, 24) ((r 1, n) :: ps))
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' → Now G.base S A sp depth w l new k heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l hs heap ∧ V.holds (r 0) heap (r 3) (ps ++ hs) K c ∧
        (q 3).setWidth 8 = (if b ∈ K then 1#8 else 0#8) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x411140#64, r, f, m', fs⟩ post := by
  subst top bytes
  have big := (now.with_pool pool).hold key
  have ready : Ready G S r m' [(r 4 + 8#64, 24)] ((r 1, n) :: (ps ++ hs)) G.deep 0 := by
    refine leads_ready big (changes_left stores) link high clear forward low_zero high_zero rfl
      thread (covered_left sub) ?_ ?_ deep (Nat.zero_le _) ⟨?_, trivial⟩
    · intro s mem
      obtain ⟨q, one, part⟩ := use s mem
      exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ one), part⟩
    · intro s mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_cons_self, .refl⟩
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨q, one, part⟩ := own s mem
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ one), part⟩
      · exact ⟨s, List.mem_cons_of_mem _ (List.mem_append_right _ mem), .refl⟩
    · exact pool.spill use far
  refine leads_pool now pool (lib.find S r f m' fs n g _ K c type map ready shown) stores rfl sub
    use (Nat.zero_le _) fun q g heap top same' forward was now still spares out frozen => ?_
  obtain ⟨pool, same, found⟩ := out
  refine next q g heap top same' forward was now still spares ⟨pool, lib.same map ?_, found⟩ frozen
  intro s mem
  rcases List.mem_append.mp mem with mem | mem
  · intro x hit
    obtain ⟨u, one, part⟩ := own s mem
    refine spares u one x (part x hit) (outside_iff.mpr fun v two other => ?_)
    obtain rfl := List.mem_singleton.mp two
    exact far s (.tail _ mem) x other hit
  · exact same s mem

/-- `mapassign` adds a key. The set may get new ranges, which join the pool. -/
theorem leads_insert (lib : SetLibrary G V)
    (now : Now G.base S A sp depth w l new (e + (V.total N - c)) m)
    (pool : Pool G.base S A sp l hs m) (type : (r 0, n, g) ∈ setTypes)
    (map : V.holds (r 0) m' (r 3) (ps ++ hs) K c) (few : K.card < N) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : G.deep ≤ depth) (clear : Away (sp, 8) [(sp + 8#64, 24)])
    (sub : Covered ((sp + 8#64, 24) :: ps) w)
    (use : Covered ((sp + 8#64, 24) :: ps) l) (key : Held G.base sp m (r 1, n))
    (bytes : keyAt m' (r 1) n = b) (shown : Shown (reads G.p) 1 (r 1, n))
    (far : Away (sp + 8#64, 24) ((r 1, n) :: ps)) (near : Away (r 1, n) ps)
    (nearer : Away (r 1, n) hs)
    (next : ∀ hs' c' q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new (e + (V.total N - c)) m' →
      Now G.base S A sp depth w l new (e + (V.total N - c')) heap → Still S.I S.start heap →
      Spares l ((sp + 8#64, 24) :: ps) m' heap →
      Pool G.base S A sp l hs' heap ∧
        V.holds (r 0) heap (r 3) (ps ++ hs') (insert b K) c' ∧
        Shown (reads G.p) 1 (q 0, 1) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x411440#64, r, f, m', fs⟩ post := by
  subst top bytes
  have both := now.with_pool pool
  have big := both.hold key
  have most : V.total (K.card + 1) ≤ V.total N := lib.mono few
  have wide : ∀ {v : List (Word × Nat)}, Covered ((r 4 + 8#64, 24) :: ps) v →
      Covered ((r 4 + 8#64, 24) :: (ps ++ hs)) (v ++ hs) := fun h s mem => by
    rw [← List.cons_append] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact covered_left h s mem
    · exact ⟨s, List.mem_append_right _ mem, .refl⟩
  have ready : Ready G S r m' [(r 4 + 8#64, 24)] ((r 1, n) :: (ps ++ hs)) G.deep
      (V.total (K.card + 1) - c) := by
    refine leads_ready big (changes_left stores) link high clear forward low_zero high_zero rfl
      thread
      (fun s one => wide sub s (List.mem_singleton.mp one ▸ .head _)) (fun s one => ?_)
      (fun s mem => ?_) deep (by omega) ⟨pool.spill ?_ far, trivial⟩
    · obtain ⟨q, one, part⟩ := wide use s (List.mem_singleton.mp one ▸ .head _)
      exact ⟨q, List.mem_cons_of_mem _ one, part⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, List.mem_cons_self, .refl⟩
      · obtain ⟨q, one, part⟩ := wide use s (.tail _ mem)
        exact ⟨q, List.mem_cons_of_mem _ one, part⟩
    · exact fun s one => use s (List.mem_singleton.mp one ▸ .head _)
  have able s (mem : s ∈ ps ++ hs) : Able G.base S s := by
    obtain ⟨q, one, part⟩ := wide sub s (.tail _ mem)
    exact (both.able q one).part part
  refine leads_go both (lib.insert S r f m' fs n g _ K c type map ready able
    (fun s mem => (List.mem_append.mp mem).elim (near s) (nearer s)) shown) (changes_left stores)
    rfl (wide sub) (by omega)
    fun q g heap top same forward was now still spares out frozen => ?_
  obtain ⟨more, c', map, le, room, fresh, elem⟩ := out
  have most' := (lib.bound map).trans (lib.mono (Finset.card_insert_le _ _))
  have after : Now G.base S A (r 4) depth w l new (e + (V.total N - c')) heap := {
    now.drop_pool with
    room := by
      have : G.heap.room A.mem + (e + (V.total N - c)) ≤ G.heap.room m' + A.cost := was.room
      change G.heap.room A.mem + (e + (V.total N - c')) ≤ G.heap.room heap + A.cost
      omega }
  have was := was.drop_pool
  have grown s (mem : s ∈ more) := Now.grow (r := s) was now.drop_pool (fresh s mem)
    fun _ mem => by cases mem
  refine next (hs ++ more) c' q g heap ‹_› same forward was after still
    (fun s mem x hit off => ?_) ⟨⟨?_, ?_, ?_, ?_⟩, by rwa [List.append_assoc] at map, elem⟩ frozen
  · refine spares s (List.mem_append_left _ mem) x hit (outside_iff.mpr fun u one other => ?_)
    rw [← List.cons_append] at one
    rcases List.mem_append.mp one with one | one
    · exact outside_iff.mp off u one other
    · exact pool.away u one s mem x other hit
  · exact fun s mem => (List.mem_append.mp mem).elim (pool.able s)
      fun mem => (grown s mem).able s List.mem_cons_self
  · exact fun s mem => (List.mem_append.mp mem).elim
      (fun mem => now.held s (List.mem_append_right _ mem))
      fun mem => (grown s mem).held s List.mem_cons_self
  · exact fun s mem => (List.mem_append.mp mem).elim (pool.mine s)
      fun mem => (grown s mem).mine s List.mem_cons_self
  · exact fun s mem => (List.mem_append.mp mem).elim (pool.away s)
      fun mem => was.away (fresh s mem) (fun q one => ⟨q, one, .refl⟩) fun _ mem => by cases mem

/-- Name the state behind a call whose rule has been applied by hand. The names
are those of the new registers, the new memory and the result. -/
macro (name := xgoNextTactic) "xgo_next " q:ident heap:ident pat:rcasesPat : tactic => do
  let id := mkIdent
  `(tactic|
    (clear $(id `now) $(id `still)
     intro $q flags $heap top same forward $(id `was) $(id `now) $(id `still) $(id `spares) out
       frozen
     replace out := And.intro out True.intro
     try simp only [↓readPut, subLiteral, addLiterals, BitVec.add_assoc, BitVec.add_zero] at top
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id `spares):ident out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     obtain ⟨$pat, -⟩ := out
     go_new))

end BtcLean.Impl.ISA.X86.Go
