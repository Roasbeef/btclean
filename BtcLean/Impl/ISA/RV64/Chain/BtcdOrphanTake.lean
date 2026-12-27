import BtcLean.Impl.ISA.RV64.Chain.BtcdOrphanError
import BtcLean.Impl.ISA.RV64.Chain.OrphanAccepted

/-!
  # btcd's processOrphans takes a block out of the pool and accepts it

  Checked claims:
  * `leads_orphanTake`: the function removes the block from the pool and calls maybeAcceptBlock.
    An error of that function ends the loop. Else the block is in the database, and no orphan has
    to be lost for its hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {O : OrphanView} {E : OrphanEntry}
  {S : Given} {H : HoldSite} {A ms os : List (Word × Nat)} {s : BestStore} {t d g w p op : Word}
  {W : Word → Word} {c : CoinState} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {k count nodes e cap : Nat} {P : Orphans}
  {es : List Orphan} {Ks : List Hash256} {q u : Nat → Word} {m : Memory} {Z : SetView}
  {times : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The function takes the orphan `o` out of the pool and accepts its block. -/
theorem leads_orphanTake (fixed : OrphanFixed G V C O E d g w Z times u)
    {K : Hash256} {a : Word} {o : Orphan}
    (h : OrphanLoop G V C O E S H A s t W c f T ms os k P es count nodes e p cap Ks (K :: Ks) q m)
    (member : o ∈ es) (parentHash : o.block.header.prevBlockHash = K)
    (pooled : P o.block.header.hash = some (o.x, o.block))
    (at_ : q 2 = E.site.sp)
    (len : readLE m (E.site.sp + 80#64) 8 = BitVec.ofNat 64 Ks.length)
    (room : readLE m (E.site.sp + 88#64) 8 = BitVec.ofNat 64 cap)
    (zero : readLE m (E.site.sp + 96#64) 8 = 0#64) (ptr : readLE m (E.site.sp + 104#64) 8 = p)
    (slot : readLE m (E.site.sp + 112#64) 8 = a) (orphan : readLE m (E.site.sp + 128#64) 8 = op)
    (block : readLE m op 8 = o.x) (shown : Shown G.p.readable 8 (op, 8))
    (mine : ∃ v ∈ os, Part (op, 8) v) (text : Text G S (q 10) o.block.header.hash.bytes)
    (next : ∀ (S' : Given) (H' : HoldSite) (s' : BestStore) (t' : Word) (W' : Word → Word)
      (c' : CoinState) (f' : List (BitVec 8) → Word) (T' : Hash256 → List BlockHeader)
      (ms' os' : List (Word × Nat)) (k' : Nat) (P' : Orphans) (es' : List Orphan)
      (count' nodes' e' : Nat) (q' : Nat → Word) (heap : Memory),
      OrphanLoop G V C O E S' H' A s' t' W' c' f' T' ms' os' k' P' es' count' nodes' e' p cap Ks
        (o.block.header.hash :: K :: Ks) q' heap → es'.length + 1 = es.length → Extends S S' →
      es'.length * E.unit G O + (G.fee + 32 * (2 * E.waiting.length + 2)) ≤ e' →
      q' 2 = E.site.sp → q' 27 = G.thread →
      readLE heap (E.site.sp + 80#64) 8 = BitVec.ofNat 64 Ks.length →
      readLE heap (E.site.sp + 88#64) 8 = BitVec.ofNat 64 cap →
      readLE heap (E.site.sp + 96#64) 8 = 0#64 → readLE heap (E.site.sp + 104#64) 8 = p →
      readLE heap (E.site.sp + 112#64) 8 = a → readLE heap (E.site.sp + 120#64) 8 = q 10 →
      Leads G.p G.lib ⟨0x2e9f56#64, q', heap⟩ (orphanReturn G V C O E u)) :
    Leads G.p G.lib ⟨0x2e9f38#64, q, m⟩ (orphanReturn G V C O E u) := by
  have run := h.state.run
  have lib := fixed.libs.index
  have rt := fixed.libs.rt
  have coins : CoinLibrary G V C H.b := h.site.1.symm ▸ fixed.libs.coins
  have code := h.code.block
  have codes := h.code
  have jumps := h.code.best.jumps
  have sp : H.sp = E.site.sp := h.site.2.2.2
  have frame : Owned G.p.readable G.p.writable 8 (H.sp, 256) := sp ▸ fixed.frame
  have flag := rt.flag
  have given : ProcessGiven G V C S E.site.b E.site.i E.site.v d g w Z times :=
    fixed.given.more (h.news.elim fun _ news => news.more)
  rw [← sp] at at_ len room zero ptr slot orphan
  have chain : readLE m (H.sp + 232#64) 8 = E.site.b := by
    rw [sp]
    exact h.chain
  set F := orphanFrame E.site.sp E.site.b ++ (A ++ es.map Orphan.field) with frameF
  have part {u : Word × Nat} (mem : u ∈ orphanFrame H.sp E.site.b) : u ∈ F :=
    List.mem_append_left _ (sp ▸ mem)
  have cover : Covered [(H.sp + 48#64, 96), (H.sp + 8#64, 40), (H.sp + 144#64, 80)] F :=
    fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact ⟨_, part (.tail _ (.tail _ (.head _))), .refl⟩
      · exact ⟨_, part (.tail _ (.head _)), .refl⟩
      · exact ⟨_, part (.tail _ (.tail _ (.tail _ (.head _)))), .refl⟩
  obtain ⟨v, inPool, opPart⟩ := mine
  have kept : ∀ r ∈ os, r ∈ H.kept := fun r mem =>
    (h.state.grants r (List.mem_append_right _ (List.mem_append_right _ mem))).1
  have opFar : Apart (op, 8) (H.sp + 48#64, 96) := fun x one two =>
    run.clear v (kept v inPool) (H.sp + 48#64, 96)
      (mem_ranges.mpr (.inr (part (.tail _ (.tail _ (.head _)))))) x (opPart x one) two
  hold_facts
  go_run
  have h₁ := h.step lib fixed.orphans (run.scratch lib coins
      (m' := Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10)) (q' := q) (by hold_stores) rfl rfl)
    (m' := Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10)) (by rw [← sp]; hold_stores)
    (fun _ _ _ _ _ => rfl) codes (show es.length * E.unit G O ≤ e from h.cost)
  have run₁ := h₁.state.run
  have grants : Grants G S { H with base := Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10) }
      (os ++ (ms ++ es.flatMap Orphan.cells)) := fun r mem => h₁.state.grants r (by
    simp only [List.mem_append] at mem ⊢
    tauto)
  have origin : ∀ r ∈ ([] : List (Word × Nat)) ++ (os ++ (ms ++ es.flatMap Orphan.cells)),
      Fresh G H.entry.mem (Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10)) H.old r := fun r mem =>
    h₁.state.origin r (by
      simp only [List.nil_append, List.mem_append] at mem ⊢
      tauto)
  have far : ∀ r ∈ os, Away r (ms ++ es.flatMap Orphan.cells) := fun r mem u at_ => by
    rcases List.mem_append.mp at_ with at_ | at_
    · exact (h₁.state.far u at_ r (List.mem_append_right _ mem)).symm
    · obtain ⟨b, inside, cell⟩ := List.mem_flatMap.mp at_
      exact (h₁.state.far' b inside u cell r mem).symm
  have far' : ∀ r ∈ os ++ (ms ++ es.flatMap Orphan.cells), Away r s.ranges := fun r mem u at_ =>
    (run₁.pool.away u at_ r (List.mem_append_right _ (grants r mem).1)).symm
  have ready := h₁.state.ready o member
  obtain ⟨j, cells⟩ := ready.fields
  have most : E.unit G O ≤ es.length * E.unit G O :=
    Nat.le_mul_of_pos_left _ (List.length_pos_of_mem member)
  have unit : E.unit G O = O.cost + E.most + G.fee + 32 * (2 * E.waiting.length + 2) := rfl
  set r := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q 11 op) 10 E.site.b) 1 3055426#64
    with regs
  have run₂ : HoldRun G V C S { H with base := Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10) } F []
      s t (C.after c.chain).headers W c E.depth e r
      (Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10)) :=
    run₁.scratch lib coins (fun _ _ => rfl) rfl rfl
  have args : Covered [(r 2 + 8#64, 16)] F := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, part (.tail _ (.head _)), by rw [run₂.top]; region⟩
  have separate : Separate [(r 2 + 8#64, 16)] [] :=
    separate_of (List.pairwise_singleton _ _) fun _ _ _ mem => nomatch mem
  have holds : O.holds S (Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10)) H.b os P := by
    have held := h₁.state.pool
    exact held
  refine run₂.exchange lib coins (ws := os) (ms := ms ++ es.flatMap Orphan.cells) (zs := [])
    (rs := [(r 2 + 8#64, 16)]) grants (run₂.pool.sub (ks := []) fun _ mem => nomatch mem)
    (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) origin far far'
    (fixed.removal.remove S r _ os o.hashes P o.block.header.hash op o.x o.block j
      (run₂.toHoldState.reads ?_ args kept fixed.deepPool
        (show O.cost ≤ e by have := h.cost; omega) separate)
      (fun r mem => (grants r (List.mem_append_left _ mem)).2.1) ?_ ?_ ?_ ?_ ?_ cells ?_ pooled
      ?_)
    args (show O.cost ≤ e by have := h.cost; omega) fun q₁ heap out renew bytes spares frozen => ?_
  · exact (by decide : (3055426#64 : Word).toNat % 2 = 0)
  · rw [run₂.top]
    change Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 16)
    region
  · rfl
  · rfl
  · exact shown
  · refine ((same_store same_refl (opFar.symm.mono ?_) _).read .refl).trans block
    exact (show Part (H.sp + 120#64, 8) (H.sp + 48#64, 96) by region)
  · exact h.site.1 ▸ holds
  · exact codes.orphans
  have codes₃ : ProcessCode G C O heap := codes.frozen frozen
  clear code jumps codes
  have code := codes₃.block
  have jumps := codes₃.best.jumps
  obtain ⟨os', new, held, word⟩ := out
  obtain ⟨run₃, grants₃, away₃, origin₃⟩ := renew os' new
  change Leads G.p G.lib ⟨3055426#64, q₁, heap⟩ (orphanReturn G V C O E u)
  have locals : ∀ x ∈ [(H.sp + 48#64, 96), (H.sp + 232#64, 24)], x ∈ F := fun x mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact part (.tail _ (.tail _ (.head _)))
    · exact part (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have spares₃ := fun x mem => spares x (locals x mem)
  change Spares [(H.sp + 48#64, 96), (H.sp + 232#64, 24)] [(r 2 + 8#64, 16)] _ heap at spares₃
  rw [run₂.top] at spares₃
  replace run := run₃
  hold_facts
  go_run
  obtain ⟨l₁, l₂, split⟩ := List.append_of_mem member
  have perm : es.Perm (o :: (l₁ ++ l₂)) := split ▸ List.perm_middle
  have mems (a : Orphan) : a ∈ es ↔ a ∈ o :: (l₁ ++ l₂) := perm.mem_iff
  have inner (x : Word × Nat) : x ∈ es.flatMap Orphan.cells ↔
      x ∈ (o :: (l₁ ++ l₂)).flatMap Orphan.cells := (perm.flatMap_right _).mem_iff
  have permF : F.Perm (o.field :: (orphanFrame E.site.sp E.site.b ++
      (A ++ (l₁ ++ l₂).map Orphan.field))) := by
    refine ((perm.map Orphan.field).append_left A |>.append_left _).trans ?_
    rw [List.map_cons, ← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have quiet : ∀ x ∈ (E.site.b + 124#64, 24) :: (A ++ es.map Orphan.field),
      Same x (Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10)) heap := fun x mem => by
    have away := orphan_quiet run₁.apart.tail.tail.tail x
      (.tail _ (.tail _ (.tail _ (.tail _ mem))))
    have at_ : x ∈ F := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.head _)))))))
      · exact List.mem_append_right _ mem
    refine fun y hit => spares x at_ y hit (outside_iff.mpr fun z one other => ?_)
    obtain rfl := List.mem_singleton.mp one
    exact away (E.site.sp + 8#64, 40) (.head _) y hit
      ((show Part (r 2 + 8#64, 16) (E.site.sp + 8#64, 40) by rw [run₂.top, sp]; region) y other)
  set r₂ := Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put q₁ 12
    (readLE m (H.sp + 248#64) 4)) 11 o.x) 10 E.site.b) 5 op) 1 3055442#64 with regs₂
  have state : OrphanState G V C O S
      { H with kept := os' ++ (ms ++ es.flatMap Orphan.cells), base := heap }
      (o.field :: (orphanFrame E.site.sp E.site.b ++ (A ++ (l₁ ++ l₂).map Orphan.field))) s t W c
      f T ms os' k (Function.update P o.block.header.hash none) (o :: (l₁ ++ l₂)) count nodes
      E.depth (e - O.cost) r₂ heap := by
    refine
      { run := (run₃.perm permF.symm).scratch lib coins (fun _ _ => rfl) rfl rfl
        base := rfl
        blocks := { h₁.state.blocks with
          index := run₃.index
          coins := run₃.coins
          nodes := lib.nodes_same h₁.state.blocks.nodes fun x mem =>
            bytes x (List.mem_append_left _ mem) }
        grants := fun x mem => grants₃ x (by
          simp only [List.mem_append] at mem ⊢
          rw [← inner] at mem
          tauto)
        origin := fun x mem => origin₃ x (by
          simp only [List.mem_append] at mem ⊢
          rw [← inner] at mem
          tauto)
        pool := h.site.1.symm ▸ held
        listed := fun K' x B some => ?_
        ready := fun a mem => ?_
        far := fun x mem y at_ => ?_
        far' := fun a mem x cell y at_ => ?_
        apart := h₁.state.apart.perm perm fun {x y} h =>
          ⟨fun z mem u at_ => (h.1 u at_ z mem).symm, h.2.symm⟩
        fields := fun a mem => ?_
        headers := fun a mem => h₁.state.headers a ((mems a).mpr mem)
        coins := h₁.state.coins
        size := h₁.state.size
        clean := h₁.state.clean
        short := h₁.state.short
        taken := h₁.state.taken.same (h.site.1.symm ▸ quiet _ (.head _)) }
    · by_cases eq : K' = o.block.header.hash
      · rw [eq, Function.update_self] at some
        cases some
      rw [Function.update_of_ne eq] at some
      obtain ⟨a, mem, rest⟩ := h₁.state.listed K' x B some
      exact ⟨a, (mems a).mp mem, rest⟩
    · have was := h₁.state.ready a ((mems a).mpr mem)
      refine was.more ⟨fun _ => id, fun _ _ => rfl⟩ was.block.fresh
        (quiet _ (.tail _ (List.mem_append_right _
          (List.mem_map_of_mem ((mems a).mpr mem))))) fun x cell =>
        bytes x (List.mem_append_right _ ((inner x).mpr (List.mem_flatMap.mpr ⟨a, mem, cell⟩)))
    · rcases List.mem_append.mp at_ with at_ | at_
      · exact h₁.state.far x mem y (List.mem_append_left _ ((inner y).mpr at_))
      · exact (away₃ y at_ x (List.mem_append_left _ (List.mem_append_left _ mem))).symm
    · exact (away₃ y at_ x (List.mem_append_left _ (List.mem_append_right _
        ((inner x).mpr (List.mem_flatMap.mpr ⟨a, mem, cell⟩))))).symm
    · refine ⟨?_, (h₁.state.fields a ((mems a).mpr mem)).2⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact .tail _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_map_of_mem mem)))
  have whole := (List.pairwise_append (l₁ := holdRanges H.i H.v []) (l₂ := F)).mp run₃.apart
  have parts := List.pairwise_append.mp whole.2.1
  have slots : Covered (orphanSlots H.sp H.b) (orphanFrame E.site.sp E.site.b) := by
    rw [h.site.1, sp]
    intro x mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨_, .tail _ (.head _), by region⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), .refl⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), .refl⟩
  have clear : ∀ x ∈ es.map Orphan.field,
      Away x (holdRanges H.i H.v (orphanSlots H.sp H.b)) := fun x mem y at_ => by
    have inF : x ∈ A ++ es.map Orphan.field := List.mem_append_right _ mem
    rcases mem_ranges.mp at_ with at_ | at_
    · exact (whole.2.2 y at_ x (List.mem_append_right _ inF)).symm
    · obtain ⟨z, inFrame, piece⟩ := slots y at_
      exact ((parts.2.2 z inFrame x inF).mono piece).symm
  have three : [(E.site.sp + 8#64, 40), (E.site.b + 240#64, 16),
      (E.site.b + 124#64, 24)].Pairwise Apart :=
    parts.1.sublist (.cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _
      .slnil)))))))
  have apart : (o.field :: orphanSlots H.sp H.b).Pairwise Apart := by
    refine List.pairwise_cons.mpr ⟨fun y at_ => clear _ (List.mem_map_of_mem member) y
      (mem_ranges.mpr (.inr at_)), ?_⟩
    rw [h.site.1, sp]
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp three
    exact List.pairwise_cons.mpr ⟨fun y at_ =>
      (first y at_).mono (show Part (E.site.sp + 8#64, 24) (E.site.sp + 8#64, 40) by region),
      rest⟩
  have covered : Covered (o.field :: orphanSlots H.sp H.b) F := fun x mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem member)),
        .refl⟩
    · obtain ⟨z, inFrame, piece⟩ := slots x mem
      exact ⟨z, List.mem_append_left _ inFrame, piece⟩
  have separate := (run₃.cover covered apart).apart
  obtain ⟨bs, parent, -⟩ := h.state.blocks.tree.known K (h.queued K (.head _))
  rw [← parentHash] at parent
  have ext : Extends E.inputs S := h.news.elim fun _ news => news.more
  have among : ∀ K' B, c.stored K' = some B → Among E.coins.stored E.waiting B := fun K' B one =>
    (h.only K' B one).imp (fun old => ⟨K', old⟩) fun ⟨a, mem, same, _⟩ => ⟨a, mem, same⟩
  have chainAmong {x : Word} {bs : List BtcLean.Block}
      (known : KnownAt G C S s.status c.stored (f (hashKey (firstHash C))) x bs) :
      ∀ B ∈ bs, Among E.coins.stored E.waiting B := fun B mem => by
    obtain ⟨j, one⟩ := List.mem_iff_getElem?.mp mem
    exact among _ B (known.block j B one).stored
  have blocks := h.state.blocks
  rw [h.site.1, h.site.2.1, h.site.2.2.1] at blocks
  obtain ⟨context, few⟩ := fixed.bounds.context S m s t c W f T ms k ext blocks among _ bs parent
  have waits := h.sub o member
  have many : c.count ≤ E.count + E.waiting.length * E.step := by
    have := h.state.coins
    have := h.coins
    omega
  have nodesFew : k ≤ E.nodes + E.waiting.length := by
    have := h.state.size
    have := h.size
    omega
  have joins := fixed.bounds.joins o waits c.count many k nodesFew bs c.chain (chainAmong parent)
    (chainAmong h.state.blocks.choice.tip) (by omega) h.state.short
  have le : E.most ≤ e - O.cost := by
    have := h.cost
    have one : E.unit G O ≤ es.length * E.unit G O :=
      Nat.le_mul_of_pos_left _ (List.length_pos_of_mem member)
    unfold OrphanEntry.unit at this one
    omega
  have less (K' : Hash256) (x : Word × BtcLean.Block)
      (got : Function.update P o.block.header.hash none K' = some x) : E.pool K' = some x := by
    by_cases eq : K' = o.block.header.hash
    · rw [eq, Function.update_self] at got
      cases got
    rw [Function.update_of_ne eq] at got
    exact h.pool K' x got
  have written : ∀ x ∈ (H.sp, 8) :: (H.sp + 48#64, 96) :: (H.sp + 144#64, 80) ::
      (H.sp + 232#64, 24) :: (A ++ es.map Orphan.field), x ∈ F ∧
      ∀ y ∈ [(H.sp + 8#64, 40), (E.site.b + 240#64, 16), (E.site.b + 124#64, 24)],
        Apart x y := fun x mem => by
    have frameApart := parts.1
    simp only [orphanFrame, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at frameApart
    obtain ⟨⟨ra₁, -, -, -, ra₂, ra₃⟩, ⟨-, -, -, one, two⟩, ⟨-, -, low₁, low₂⟩,
      ⟨-, high₁, high₂⟩, ⟨last₁, last₂⟩, -⟩ := frameApart
    rw [← sp] at ra₁ ra₂ ra₃ one two low₁ low₂ high₁ high₂ last₁ last₂
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨part (.head _), ra₁, ra₂, ra₃⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨part (.tail _ (.tail _ (.head _))),
        (show Apart (H.sp + 48#64, 96) (H.sp + 8#64, 40) by region), low₁, low₂⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨part (.tail _ (.tail _ (.tail _ (.head _)))),
        (show Apart (H.sp + 144#64, 80) (H.sp + 8#64, 40) by region), high₁, high₂⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨part (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
        (show Apart (H.sp + 232#64, 24) (H.sp + 8#64, 40) by region), last₁, last₂⟩
    have cross := fun y inFrame => (parts.2.2 y inFrame x mem).symm
    refine ⟨List.mem_append_right _ mem, ?_, cross _ ?_, cross _ ?_⟩
    · rw [sp]
      exact cross _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have after (L : List (Word × Nat)) (heap' : Memory)
      (kept : Spares L (holdRanges H.i H.v (orphanSlots H.sp H.b)) heap heap') (x : Word × Nat)
      (mem : x ∈ (H.sp, 8) :: (H.sp + 48#64, 96) :: (H.sp + 144#64, 80) ::
        (H.sp + 232#64, 24) :: (A ++ es.map Orphan.field)) (inside : x ∈ L) :
      Same x (Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10)) heap' := fun y hit => by
    obtain ⟨inF, quiet⟩ := written x mem
    have one := spares x inF y hit (outside_iff.mpr fun z one other => by
      obtain rfl := List.mem_singleton.mp one
      exact quiet _ (.head _) y hit ((show Part (r 2 + 8#64, 16) (H.sp + 8#64, 40) by
        rw [run₂.top]; region) y other))
    refine (kept x inside y hit (outside_iff.mpr fun z inSlot other => ?_)).trans one
    rcases mem_ranges.mp inSlot with inSlot | inSlot
    · exact whole.2.2 z inSlot x inF y other hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inSlot
      rcases inSlot with rfl | rfl | rfl
      · exact quiet _ (.head _) y hit
          ((show Part (H.sp + 8#64, 24) (H.sp + 8#64, 40) by region) y other)
      · exact quiet _ (.tail _ (.head _)) y hit (h.site.1 ▸ other)
      · exact quiet _ (.tail _ (.tail _ (.head _))) y hit (h.site.1 ▸ other)
  refine leads_orphanAccept (S := S) (dd := d) (d := E.depth - 136) (cost := E.most)
    (bs := bs) (step := E.step) (g := g) (w := w) (Z := Z) (times := times) state ?libs
    ?orphans ?given fixed.math codes₃ (by have := fixed.deep; omega)
    (by have := fixed.deep'; omega) (by have := fixed.deep; omega) ?spill ?lock ?sub separate
    parent ?context few ?a₀ ?a₁ ?slow ?link ?cheap le (Function.update_self _ _ _) ?others
    ?clear joins.2 ?refused ?taken
  case libs =>
    change BestLibs G V C H.b g w
    rw [h.site.1]
    exact fixed.libs
  case orphans =>
    change OrphanLibrary G O H.b
    rw [h.site.1]
    exact fixed.orphans
  case given =>
    change ProcessGiven G V C S H.b H.i H.v d g w Z times
    rw [h.site.1, h.site.2.1, h.site.2.2.1]
    exact given
  case spill =>
    change Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 24)
    region
  case lock =>
    change Owned G.p.readable G.p.writable 4 (H.b + 124#64, 24)
    rw [h.site.1]
    exact fixed.lock
  case sub =>
    intro x mem
    obtain ⟨z, inFrame, piece⟩ := slots x mem
    exact ⟨z, mem_ranges.mpr (.inr (List.mem_append_left _ inFrame)), piece⟩
  case context =>
    change ContextGiven G C S H.b (f (hashKey o.block.header.prevBlockHash)) (C.after bs).headers
      0#64 0#64 (fun _ _ => true) (· = .none)
    rw [h.site.1]
    exact context
  case a₀ => exact h.site.1.symm
  case a₁ => rfl
  case slow =>
    change BitVec.setWidth 64 (BitVec.setWidth 32 (readLE m (H.sp + 248#64) 4)) &&& 1#64 = 0#64
    rw [sp, h.flags, show BitVec.setWidth 64 (BitVec.setWidth 32 E.flags) = E.flags by
      have := fixed.flags
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      omega]
    exact fixed.slow
  case link => exact (by decide : (3055442#64 : Word).toNat % 2 = 0)
  case cheap =>
    rw [h.state.clean, Finset.card_empty]
    exact joins.1
  case others =>
    exact fun x mem => List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  case clear =>
    exact fun x mem => clear _ (List.mem_map_of_mem ((mems x).mpr (.tail _ mem)))
  case refused =>
    intro q' heap' error run' fresh blocks' lock' bytes spares' frozen
    have returns : readLE heap' H.sp 8 = E.ret := by
      have one := after _ heap' spares' (H.sp, 8) (.head _)
        (List.mem_append_left _ (sp ▸ .head _))
      have two : Same (H.sp, 8) m heap' := fun x hit => (one x hit).trans
        (same_store same_refl (show Apart (H.sp + 120#64, 8) (H.sp, 8) by region) _ x hit)
      refine (two.read .refl).trans ?_
      rw [sp]
      exact h.link
    have held' : O.holds S heap' E.site.b os' (Function.update P o.block.header.hash none) :=
      fixed.orphans.same (h.site.1 ▸ held) fun x mem =>
        bytes x (List.mem_append_right _ mem)
    have lockAt : LockAt heap' (E.site.b + 124#64) 1#64 0xc0000000#64 0#64 := by
      rw [← h.site.1]
      exact lock'
    have origin' : ∀ r ∈ ms ++ os', Fresh G H.entry.mem heap' H.old r := fun x mem =>
      fresh x (by
        simp only [List.mem_append] at mem ⊢
        tauto)
    exact leads_orphanError (S := S)
      (H := { H with kept := ms ++ ((l₁ ++ l₂).flatMap Orphan.cells ++ os'), base := heap' })
      fixed run' (codes₃.frozen frozen) ⟨h.site.1, h.site.2.1, h.site.2.2.1⟩ h.next h.news blocks'
      held' lockAt origin' h.stored h.only (fun K' x => less K' x) returns sp error
  case taken =>
    intro N H' s' t' c' W' f' T' ms' k' q' heap' ext' equal next' _ stored answer fresh live state'
      spares' frozen
    obtain ⟨hb, hi, hv, hsp, hmem⟩ := equal
    have stays (x : Word × Nat)
        (mem : x ∈ (E.site.sp, 8) :: (E.site.sp + 144#64, 80) :: (E.site.sp + 232#64, 24) :: A) :
        Same x m heap' := by
      rw [← sp] at mem
      have one : Same x (Btcd.RiscV.storeLE 8 m (H.sp + 120#64) (q 10)) heap' := by
        refine after _ heap' spares' x ?_ ?_
        · simp only [List.mem_cons] at mem ⊢
          rcases mem with rfl | rfl | rfl | mem
          · exact .inl rfl
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inr (.inr (.inr (.inr (List.mem_append_left _ mem))))
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact List.mem_append_left _ (sp ▸ .head _)
          rcases List.mem_cons.mp mem with rfl | mem
          · exact List.mem_append_left _ (sp ▸ .tail _ (.tail _ (.tail _ (.head _))))
          rcases List.mem_cons.mp mem with rfl | mem
          · exact List.mem_append_left _
              (sp ▸ .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
          exact List.mem_append_right _ (List.mem_append_left _ mem)
      have slot : Apart (H.sp + 120#64, 8) x := by
        rcases List.mem_cons.mp mem with rfl | mem
        · region
        rcases List.mem_cons.mp mem with rfl | mem
        · region
        rcases List.mem_cons.mp mem with rfl | mem
        · region
        have cross := (List.pairwise_append.mp whole.2.1).2.2 (E.site.sp + 48#64, 96)
          (.tail _ (.tail _ (.head _))) x (List.mem_append_left _ mem)
        rw [← sp] at cross
        exact cross.mono (show Part (H.sp + 120#64, 8) (H.sp + 48#64, 96) by region)
      exact fun y hit => (one y hit).trans (same_store same_refl slot _ y hit)
    have locals (piece : Word × Nat) (inside : Part piece (H.sp + 48#64, 96))
        (apart : Apart (H.sp + 120#64, 8) piece) : Same piece m heap' := fun y hit =>
      (after _ heap' spares' (H.sp + 48#64, 96) (.tail _ (.head _))
        (List.mem_append_left _ (sp ▸ .tail _ (.tail _ (.head _)))) y (inside y hit)).trans
        (same_store same_refl apart _ y hit)
    have loop := h.accepted (N := N) (H' := H') (ms' := ms') (os' := os') (s' := s') (t' := t')
      (W' := W') (c' := c') (f' := f') (T' := T') (k' := k') (es' := l₁ ++ l₂) (q' := q')
      (heap := heap') member pooled perm state' ⟨hb, hi, hv, hsp, hmem⟩
      ⟨next'.base, next'.fresh, next'.ends⟩ stored ext' fresh live (codes₃.frozen frozen) stays
    change Leads G.p G.lib ⟨3055442#64, q', heap'⟩ (orphanReturn G V C O E u)
    rcases answer with fine | ⟨error, -⟩
    · have code' := loop.code.block
      have jumps' := loop.code.best.jumps
      have place : H'.sp = E.site.sp := hsp.trans sp
      have top' : q' 2 = E.site.sp := loop.state.run.top.trans place
      have thread' := loop.state.run.thread
      have local' (n : Word) (piece : Part (H.sp + n, 8) (H.sp + 48#64, 96))
          (apart : Apart (H.sp + 120#64, 8) (H.sp + n, 8)) :
          readLE heap' (H.sp + n) 8 = readLE m (H.sp + n) 8 :=
        (locals _ piece apart).read .refl
      have saved : readLE heap' (E.site.sp + 120#64) 8 = q 10 := by
        rw [← sp]
        have one := after _ heap' spares' (H.sp + 48#64, 96) (.tail _ (.head _))
          (List.mem_append_left _ (sp ▸ .tail _ (.tail _ (.head _))))
        refine (one.read (show Part (H.sp + 120#64, 8) (H.sp + 48#64, 96) by region)).trans ?_
        simp only [readMemory]
      replace run := loop.state.run
      hold_facts
      go_run 462
      refine next (S.keep heap' N) H' s' t' W' c' f' T' ms' os' k' _ (l₁ ++ l₂) (count + E.step)
        (nodes + 1) (e - O.cost - E.most) q' heap' loop (by rw [perm.length_eq, List.length_cons])
        ext' ?room top' thread' ?len ?cap ?zero ?ptr ?slot saved
      case room =>
        have := h.cost
        rw [perm.length_eq, List.length_cons, Nat.succ_mul] at this
        unfold OrphanEntry.unit at this ⊢
        omega
      case len =>
        rw [← sp]
        exact (local' 80#64 (by region) (by region)).trans len
      case cap =>
        rw [← sp]
        exact (local' 88#64 (by region) (by region)).trans room
      case zero =>
        rw [← sp]
        exact (local' 96#64 (by region) (by region)).trans zero
      case ptr =>
        rw [← sp]
        exact (local' 104#64 (by region) (by region)).trans ptr
      case slot =>
        rw [← sp]
        exact (local' 112#64 (by region) (by region)).trans slot
    · have place : H'.sp = E.site.sp := hsp.trans sp
      have pool' : O.holds (S.keep heap' N) heap' E.site.b os'
          (Function.update P o.block.header.hash none) := by
        rw [← loop.site.1]
        exact loop.state.pool
      have lockAt : LockAt heap' (E.site.b + 124#64) 1#64 0xc0000000#64 0#64 := by
        rw [← loop.site.1]
        exact loop.state.taken
      have origin' : ∀ x ∈ ms' ++ os', Fresh G H'.entry.mem heap' H'.old x := fun x mem =>
        loop.state.origin x (by
          rcases List.mem_append.mp mem with mem | mem
          · exact List.mem_append_left _ mem
          · exact List.mem_append_right _ (List.mem_append_right _ mem))
      have link' : readLE heap' H'.sp 8 = E.ret := by
        rw [place]
        exact loop.link
      exact leads_orphanError (S := S.keep heap' N) (H := H') fixed loop.state.run loop.code
        ⟨loop.site.1, loop.site.2.1, loop.site.2.2.1⟩ loop.next loop.news loop.state.blocks pool'
        lockAt origin' loop.stored loop.only loop.pool link' place error

end BtcLean.Impl.ISA.RV64.Chain
