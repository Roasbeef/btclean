import BtcLean.Impl.ISA.RV64.Chain.Active.TryAddTip
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedCalls
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # A new candidate in the loop of `ReceivedBlockTransactions` of Core on RV64

  Checked claims:
  * `leads_receivedCandidates`: the loop offers the block to the one `Chainstate` of the node as a
    candidate for the best chain.
  * `WithTip.parts`: a new candidate adds at most one range, and that range was not in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {S : Word × Nat}
  {cell x f g : Word} {K : ChainPlace} {V W : ChainView} {u : Nat → Word} {m : Memory}
  {post : State → Prop} {c : Nat}

/-- A new candidate adds at most one range, and that range was not in use. -/
theorem WithTip.parts (h : WithTip H V x m W) :
    ∀ r ∈ selectionParts S K W, r ∈ selectionParts S K V ∨ Unused H m r := by
  obtain ⟨T, key, rfl, ⟨_, rfl, rfl⟩ | ⟨_, _, a, perm, new⟩⟩ := h
  · exact fun _ mem => .inl mem
  intro r mem
  have set : (setParts (K.state + 160#64) T.list).Perm
      ((a, 40) :: setParts (K.state + 160#64) V.tips.list) :=
    ((perm.map _).cons _).trans (List.Perm.swap _ _ _)
  have all : (selectionParts S K { V with tips := T, key := key }).Perm
      ((a, 40) :: selectionParts S K V) :=
    ((set.append_right _).append_left [S, (K.state + 72#64, 32),
      (V.array, 8 * V.active.length), (K.chainman + 24#64, 8)]).trans List.perm_middle
  rcases List.mem_cons.mp (all.mem_iff.mp mem) with rfl | old
  · exact .inr new
  · exact .inl old

set_option maxRecDepth 65536 in
/-- For the block in S1, `ReceivedBlockTransactions` asks for the list of the `Chainstate`
objects, calls `TryAddBlockIndexCandidate` for each of them and returns the list. The node has one
`Chainstate`. -/
theorem leads_receivedCandidates (calls : ReceivedCalls p lib H K c) (cover : TipCover p lib H)
    (host : Host p lib cell m) (code : ChainCode p m)
    (stack : Owned p.readable p.writable 16 (u 2 - 4272#64, 4672))
    (here : SelectionAt p H (u 2 - 4272#64, 4672) K V m)
    (site : ActiveSite p lib H f g (u 2 - 4272#64, 4672) K V m)
    (pointer : H.Owned m (K.chainman + 16#64) 8) (known : x ∈ K.known)
    (tip : ∀ k, V.active.getLast? = some k → k ∈ K.known) (room : ∃ k, H.room m (k + c + 1))
    (u9 : u 9 = x) (u10 : u 10 = u 2 + 160#64) (u11 : u 11 = K.chainman)
    (next : ∀ (v : Nat → Word) (fin : Memory) (W : ChainView),
      SelectionAt p H (u 2 - 4272#64, 4672) K W fin →
      (Behind K V x ∧ W = V ∨ ¬Behind K V x ∧ WithTip H V x m W) →
      Since H [] ((u 2 - 4272#64, 4272) :: (u 2 + 160#64, 24) :: (mainLock, 40) ::
        setParts (K.state + 160#64) V.tips.list) (c + 1) m fin →
      Frozen p m fin → v 2 = u 2 → Keeps [3, 4, 9, 19, 20, 21, 22, 23, 24, 25, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 668#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 620#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have used := here.used _ (.head _)
  have callee : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096) := by region
  have low : Part (u 2 - 4096#64, 4096) (u 2 - 4272#64, 4672) := by region
  have list : Part (u 2 + 160#64, 24) (u 2 - 4272#64, 4672) := by region
  have apart : Apart (u 2 - 4096#64, 4096) (u 2 + 160#64, 24) := by region
  have object : Owned p.readable p.writable 8 (u 2 + 160#64, 24) := by region
  have code' := code.chain .receivedBlock
  rv_run code'
  refine leads_handed (calls.lists (s := u 2 + 160#64)
      ⟨by change (2938280#64 : Word).toNat % 2 = 0; decide, callee, used_part used low⟩
      object (used_part used list) apart (by rv_fact) (by rv_fact) site.value
      (room.imp fun k all => room_fewer (n := 1) all))
    keep fun q heap q2 saves _ out same => ?_
  change Leads p lib ⟨2938280#64, q, heap⟩ post
  obtain ⟨v, listed, d0, d1, d2, d3, real, block, vector, fresh⟩ := out
  rw [BitVec.add_assoc] at d1 d2
  change readLE heap (u 2 + 168#64) 8 = v + 8#64 at d1
  change readLE heap (u 2 + 176#64) 8 = v + 8#64 at d2
  change Since H [] [(u 2 - 4096#64, 4096), (u 2 + 160#64, 24)] c m heap at listed
  change q 2 = u 2 at q2
  have inside : ∀ r ∈ [(u 2 - 4096#64, 4096), (u 2 + 160#64, 24)],
      Part r (u 2 - 4272#64, 4672) :=
    List.forall_mem_cons.mpr ⟨low, List.forall_mem_singleton.mpr list⟩
  have here1 := here.quiet listed inside
  have word : Copy m heap (K.chainman + 16#64) (K.chainman + 16#64) 8 :=
    listed.copy pointer fun r mem => site.above.mono (inside r mem)
  have site1 : ActiveSite p lib H f g (u 2 - 4272#64, 4672) K V heap :=
    { site with
      code := site.code.frozen same
      lock := site.lock.frozen same
      taken := listed.owned site.taken
      value := (read_copied word).trans site.value }
  have host1 := host.frozen same
  have code1 := code.frozen same
  have code' := code1.chain .receivedBlock
  have ⟨s9, s21⟩ : q 9 = x ∧ q 21 = u 21 := by
    exact ⟨(saves 9 (by decide)).trans u9, saves 21 (by decide)⟩
  have other : v + 8#64 ≠ v := by bv_omega
  rv_run code'
  refine leads_branch (fun one => absurd one other) fun _ => ?_
  rv_run code'
  have frame : Owned p.readable p.writable 16 (u 2 - 4272#64, 4272) := by region
  have most : Part (u 2 - 4272#64, 4272) (u 2 - 4272#64, 4672) := by region
  refine leads_handed (leads_tryAddTip (e := x) (K := K) (V := V) host1 code1 cover
      (by change (2938298#64 : Word).toNat % 2 = 0; decide)
      (by change Owned p.readable p.writable 16 (q 2 - 4272#64, 4272); rw [q2]; exact frame)
      (S := (u 2 - 4272#64, 4672))
      (by change Part (q 2 - 4272#64, 4272) _; rw [q2]; exact most)
      (by rv_fact) (by rv_fact) here1 site1 known tip
      (room.imp fun k all => listed.room (k + 1) (by rwa [Nat.add_right_comm])))
    host1.keep fun t out t2 kept _ tried same2 => ?_
  change Leads p lib ⟨2938298#64, t, out⟩ post
  obtain ⟨W, chosen, added, answer⟩ := tried
  change Since H [] ((q 2 - 4272#64, 4272) :: (mainLock, 40) ::
    setParts (K.state + 160#64) V.tips.list) 1 heap out at added
  rw [q2] at added
  change t 2 = q 2 at t2
  rw [q2] at t2
  have ⟨t8, t18, t26⟩ : t 8 = v ∧ t 18 = v + 8#64 ∧ t 26 = v := by
    exact ⟨kept 8 (by decide), kept 18 (by decide), kept 26 (by decide)⟩
  have under : ∀ r ∈ selectionParts (u 2 - 4272#64, 4672) K V, H.Owned heap r.1 r.2 := here1.used
  have end_ : Copy heap out (u 2 + 176#64) (u 2 + 176#64) 8 := by
    have mine : Part (u 2 + 176#64, 8) (u 2 - 4272#64, 4672) := by region
    refine added.copy (used_part (under _ (.head _)) mine) ?_
    refine List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr ⟨?_, fun r mem => ?_⟩⟩
    · exact (site1.off _ (.head _)).mono_right mine
    · exact (here1.below.2.2.2.1 r mem).symm.mono_right mine
  have d4 := (read_copied end_).trans d2
  have code2 := code1.frozen same2
  have code' := code2.chain .receivedBlock
  rv_run code'
  rv_run code'
  refine leads_branch (fun none => absurd none real) fun _ => ?_
  rv_run code'
  have size : v + 8#64 - v = BitVec.ofNat 64 8 := by bv_omega
  refine leads_handed (leads_delete (H := H) (n := 8) cover.heaps
      (by change (2938324#64 : Word).toNat % 2 = 0; decide)
      (by change Owned p.readable p.writable 16 (t 2 - 4096#64, 4096); rw [t2]; exact callee)
      size (by decide)
      (by change H.block out v 8; exact added.blocks v 8 (by decide) real block (by simp)))
    host.keep fun z fin z2 rest _ released same3 => ?_
  change Leads p lib ⟨2938324#64, z, fin⟩ post
  change H.Release [(t 2 - 4096#64, 4096)] out fin v 8 at released
  change z 2 = t 2 at z2
  rw [t2] at released z2
  have big : Since H [] ((u 2 - 4272#64, 4272) :: (u 2 + 160#64, 24) :: (mainLock, 40) ::
      setParts (K.state + 160#64) V.tips.list) (c + 1) m fin := by
    have one := listed.parts (T := (u 2 - 4272#64, 4272) :: (u 2 + 160#64, 24) :: (mainLock, 40) ::
      setParts (K.state + 160#64) V.tips.list) (List.forall_mem_cons.mpr
      ⟨⟨_, .head _, by region⟩, List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩⟩)
    have two := one.trans added (by simp) (List.forall_mem_cons.mpr
      ⟨.inl ⟨_, .head _, .refl⟩, fun r mem => .inl ⟨r, .tail _ (.tail _ mem), .refl⟩⟩)
    exact two.trans (.release released)
      (List.forall_mem_singleton.mpr ⟨Nat.le_of_ble_eq_true rfl, fresh⟩)
      (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, by region⟩))
  have vector' : H.Owned heap v 8 := H.inside _ _ _ block
  have new : ∀ r ∈ selectionParts (u 2 - 4272#64, 4672) K W, Apart (v, 8) r := by
    have old : ∀ r ∈ selectionParts (u 2 - 4272#64, 4672) K V, Apart (v, 8) r := fun r mem =>
      fresh.apart (here.used r mem)
    rcases answer with ⟨_, rfl⟩ | ⟨_, more⟩
    · exact old
    intro r mem
    rcases WithTip.parts more r mem with mem | unused
    · exact old r mem
    · exact (unused.apart vector').symm
  have after : SelectionAt p H (u 2 - 4272#64, 4672) K W fin := by
    refine chosen.across (.release released)
      (List.forall_mem_singleton.mpr (Nat.le_of_ble_eq_true rfl))
      (List.forall_mem_singleton.mpr new)
      (List.forall_mem_singleton.mpr (.inl (by region)))
  exact next z fin W after (answer.imp_right fun ⟨under, more⟩ => ⟨under, more.since listed⟩) big
    ((same.trans same2).trans same3) z2 (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
