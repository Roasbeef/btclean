import BtcLean.Impl.ISA.RV64.Chain.BestSwitched
import BtcLean.Impl.ISA.RV64.Chain.BtcdBestNodes
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchNone
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchWhole

/-!
  # btcd's connectBestChain for another branch with more work

  Checked claims:
  * `leads_bestSwitch`: the function changes the best chain to the other branch if all of its
    blocks are valid. Otherwise the best chain stays, and the status of the nodes says so.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given}
  {rs old : List (Word × Nat)} {u q : Nat → Word} {i v t g g' g₁ o₁ f₁ : Word} {s : BestStore}
  {l a : List BlockHeader} {xs ys F : List BtcLean.Block} {P : BtcLean.Block} {W : Word → Word}
  {c : CoinState} {depth e j cost T N : Nat} {m m₀ : Memory}

/-- The cost for `k` blocks to detach and `n` blocks to attach. The index has `d` changed
nodes. -/
def bestSwitchCost (G : Program) (V : IndexView) (C : CoinView) (T N d k n : Nat) : Nat :=
  bestNodesCost G V d k n + reorganizeCost G V C T N k n + 16 * G.fee

/-- The ranges of the frame that reorganizeChain leaves alone. -/
abbrev bestLeft (u : Nat → Word) : List (Word × Nat) :=
  [(u 2 + 18446744073709551328#64, 8), (u 2 + 18446744073709551360#64, 256), (u 2 + 8#64, 24)]

/-- The frame without the first words of the area for the arguments. -/
private theorem hits_split {sp x : Word} (hit : Hits (sp, 288) x) :
    Hits (sp, 8) x ∨ Hits (sp + 8#64, 24) x ∨ Hits (sp + 32#64, 256) x := by
  simp only [Hits] at hit ⊢
  bv_omega

/-- The last node of the branch is the new one. -/
private theorem climb_last {y : Word} {n : Nat} (pos : 0 < n) :
    (climb S y n).getLast? = some y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt pos
  simp [climb, List.range_succ_eq_map, back]

set_option maxRecDepth 65536 in
/-- The function changes the best chain to the other branch, or the best chain stays. -/
theorem leads_bestSwitch (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C (u 10)) (undo : UndoLibrary G V C (u 10) g)
    (db : Database G V S i g') (works : ¬V.fails) (types : SwitchTypes S) (types' : BtcdTypes S)
    (logs : LogTypes S) (list : Constant S btcdRV64ListTypeBase btcdRV64ListType)
    (elem : Constant S btcdRV64ElementTypeBase btcdRV64ElementType)
    (closure : Constant S btcdRV64FlushClosureTypeBase btcdRV64FlushClosureType)
    (output : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (logger : InfoLogger G S 0xa77560#64 g₁ o₁ f₁)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (locks : Linked G.p BtcdLockRV64.image m) (index : Linked G.p BtcdIndexRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (parts : Linked G.p ConnectPart.image m)
    (starts : Linked G.p SwitchPart.image m) (checks : Linked G.p VerifyPart.image m)
    (coinCode : Linked G.p C.code m) (deep : G.deep + 1168 ≤ depth) (deep' : C.deep + 656 ≤ depth)
    (chain : ChainAt G S (u 11) a) (fork : ForkAt S (u 11) a t l j) (pos : 0 < j)
    (two : 2 ≤ a.length) (above : j < a.length)
    (status : ∀ i < a.length, (back S (u 11) i + 112#64, 1) ∈ s.status)
    (plan : (∀ k, k = 1 ∨ k < a.length - j → W (back S (u 11) k) &&& 12#64 = 0#64) →
      SwitchPlan G C S W s.status c t l (descend S t (l.length - j))
        (climb S (u 11) (a.length - j)) xs ys F P)
    (tip : l = (C.after c.chain).headers) (settled : c.ahead = none)
    (store : StoreSite G S (u 10) g) (cache : Shown G.p.readable 8 (u 10 + 184#64, 8))
    (cache' : Within S.I (u 10 + 184#64, 8))
    (size : s.dirty.card + (a.length - j) ≤ N)
    (fits : c.count + 2 * (switchCount xs + switchCount ys) + P.size ≤ T)
    (tall : F.length + ys.length < 2 ^ 31)
    (run : BestRun G V C S ⟨u 2, rs, cost, m₀⟩ old u i v s t l W c depth e q m)
    (cheap : bestSwitchCost G V C T N s.dirty.card (l.length - j) (a.length - j) ≤ e) :
    Leads G.p G.lib ⟨0x2dee82#64, q, m⟩ (Returned G ⟨btcdRV64BestConnectBase, u, m₀⟩ rs cost
      (BestSwitched G V C S m₀ old u i v s t l W c ys F (a.length - j) T)) := by
  unfold bestSwitchCost at cheap
  have rest := run.rest
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := id rest
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := id site
  refine ((leads_bestNodes rt lib coins list elem types' logs logger code jumps locks index views
    parts (by omega) chain fork pos two status run (by omega)).frozen G.keep).bind ?_
  clear run
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨D, L, ds, ls, vs, ws, K, hs, W', base, ⟨here, r₁, r₁₀, r₁₁, r₁₂⟩,
    ⟨back₁, chain₁⟩, lists, split, run⟩, frozen⟩
  dsimp only at here r₁ r₁₀ r₁₁ r₁₂ back₁ chain₁ lists run frozen
  rv_transport frozen
  subst here
  have open_ : u 2 + 18446744073709551328#64 = u 2 + 18446744073709551080#64 + 248#64 := by
    bv_omega
  have use : Covered [(u 2 + 18446744073709551080#64 + 256#64, 24)] (bestFrame u) :=
    List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩
  have leave : Covered (bestLeft u) (bestFrame u) := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨_, .head _, by region⟩
    · exact ⟨_, .head _, by region⟩
    · exact ⟨_, .tail _ (.head _), .refl⟩
  have far : ∀ r ∈ bestLeft u, Away r [(u 2 + 18446744073709551080#64 + 256#64, 24)] := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> region
  have cover : ∀ r ∈ bestFrame u, ∀ x, Hits r x →
      ∃ w ∈ [(u 2 + 18446744073709551080#64 + 256#64, 24)] ++ bestLeft u, Hits w x := by
    intro r mem x hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp only [BitVec.add_assoc, addLiterals]
      rcases hits_split hit with one | one | one
      · exact ⟨_, .tail _ (.head _), one⟩
      · refine ⟨_, .head _, ?_⟩
        simpa only [BitVec.add_assoc, addLiterals] using one
      · refine ⟨_, .tail _ (.tail _ (.head _)), ?_⟩
        simpa only [BitVec.add_assoc, addLiterals] using one
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), hit⟩
  have even : (q₁ 1).toNat % 2 = 0 := by rw [r₁]; decide
  have own : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551080#64 + 256#64, 24) := by
    region
  rcases split with ⟨clean, rfl, rfl, rfl, rfl⟩ | ⟨k, low, known, rfl, rfl, rfl, rfl⟩
  · have one : (descend S t (l.length - j)).length = l.length - j := by simp [descend]
    have two : (climb S (u 11) (a.length - j)).length = a.length - j := length_climb _ _ _
    refine ((leads_reorganize (T := T) (N := N) (d := depth - 656)
      (sp := u 2 + 18446744073709551080#64) (b := bestLeft u) rt blocks lib
      coins undo types types' logs output logger jumps views starts checks coinCode locks index run
      open_ (by omega) (by omega) (by omega) use leave far cover own even r₁₀ r₁₁ r₁₂ lists
      (fun r mem => ?_) (plan clean) store cache cache' siteShown (by rw [two]; exact size) fits
      tall
      (by rw [one, two]; omega)).frozen G.keep).bind ?_
    · exact List.mem_append_right _ (List.mem_append_left _ mem)
    clear run
    rintro ⟨at₂, q₂, heap₂⟩ ⟨⟨here₂, same, out⟩, frozen⟩
    dsimp only at here₂ same out frozen
    rv_transport frozen
    rw [r₁] at here₂
    subst here₂
    have back₂ := ((same _ (.head _)).read .refl).trans back₁
    have chain₂ : readLE heap₂ (u 2 + 8#64) 8 = u 10 :=
      ((same _ (.tail _ (.tail _ (.head _)))).read (by region)).trans chain₁
    rcases out with ⟨z, z', passing, x, s', c', out⟩ | ⟨table, J, k, y, B, s', c', h₁, h₂, out⟩ |
      ⟨some, other, passing, J, k, x, B, s', h₁, h₂, out⟩
    · refine (leads_bestEnd rt lib db works closure jumps locks index parts (by omega) rest back₂
        chain₂ out.run.toHoldState (by rw [one, two]; omega)).mono fun o back => back.imp
          fun q' heap ⟨r₁₀, r₁₁, r₁₂, cash, hs', fresh, idx⟩ => ?_
      obtain rfl : u 11 = x := Option.some.inj ((climb_last (by omega)).symm.trans out.tip)
      exact .switched clean (two ▸ passing) out.exist (by rw [r₁₀, z]; rfl) (r₁₁.trans z)
        { s' with marks := hs', dirty := ∅ } c' out.status rfl out.chain out.stored out.blocks
          out.settled out.count ⟨fresh, idx, coins.same out.run.coins cash⟩
    · refine (leads_bestEnd rt lib db works closure jumps locks index parts (by omega) rest back₂
        chain₂ out.run.toHoldState (by rw [one, two]; omega)).mono fun o back => back.imp
          fun q' heap ⟨r₁₀, r₁₁, r₁₂, cash, hs', fresh, idx⟩ => ?_
      have no : ¬q₂ 10 = 0#64 := by rw [table]; decide
      rw [h₂] at idx
      exact .refused clean k y B (h₂ ▸ out.here) out.block out.passing out.refused
        (r₁₀.trans (ite_eq_right no)) (r₁₁.trans table) { s' with marks := hs', dirty := ∅ } c'
          out.moved.status rfl out.more out.view (out.count.trans (by omega))
            ⟨fresh, idx, coins.same out.run.coins cash⟩
    · refine (leads_bestEnd rt lib db works closure jumps locks index parts (by omega) rest back₂
        chain₂ out.state (by rw [one, two]; omega)).mono fun o back => back.imp
          fun q' heap ⟨r₁₀, r₁₁, r₁₂, cash, hs', fresh, idx⟩ => ?_
      exact .missing clean (two ▸ passing) k B out.block out.missing
        (r₁₀.trans (ite_eq_right some)) (r₁₁ ▸ some) (r₁₁ ▸ other)
  · obtain rfl : ds = [] := List.length_eq_zero_iff.mp lists.one.values.length_eq
    obtain rfl : ls = [] := List.length_eq_zero_iff.mp lists.two.values.length_eq
    refine ((leads_reorganizeNone (d := depth - 248) (sp := u 2 + 18446744073709551080#64)
      (b := bestLeft u) rt lib coins types types' logs logger jumps views starts checks index run
      open_ (by omega) (by omega) use leave far cover own even r₁₀ r₁₁ r₁₂ lists
      (fun r mem => ?_) tip settled store cache cache' (by omega)).frozen G.keep).bind ?_
    · exact List.mem_append_right _ (List.mem_append_left _ mem)
    clear run
    rintro ⟨at₂, q₂, heap₂⟩ ⟨⟨here₂, z, z', same, cs, run⟩, frozen⟩
    dsimp only at here₂ z z' same run frozen
    rv_transport frozen
    rw [r₁] at here₂
    subst here₂
    have back₂ := ((same _ (.head _)).read .refl).trans back₁
    have chain₂ : readLE heap₂ (u 2 + 8#64) 8 = u 10 :=
      ((same _ (.tail _ (.tail _ (.head _)))).read (by region)).trans chain₁
    refine (leads_bestEnd rt lib db works closure jumps locks index parts (by omega) rest back₂
      chain₂ run.toHoldState (by omega)).mono fun o back => back.imp
        fun q' heap ⟨r₁₀, r₁₁, r₁₂, cash, hs', fresh, idx⟩ => ?_
    exact .invalid k low known (by rw [r₁₀, z]; rfl) (r₁₁.trans z) hs' cs
      ⟨fresh, idx, coins.same run.coins cash⟩

end BtcLean.Impl.ISA.RV64.Chain
