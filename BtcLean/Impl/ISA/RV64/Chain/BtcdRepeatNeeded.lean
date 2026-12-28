import BtcLean.Impl.ISA.RV64.Chain.BtcdNode
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.Bip34At
import BtcLean.Impl.ISA.RV64.Chain.Go.Compare
import BtcLean.Impl.ISA.RV64.Chain.Go.RepeatHashes
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # Whether BIP30 applies to a block in btcd on RV64

  Checked claims:
  * `leads_repeatAncestor`: the loop finds the ancestor at any height.
  * `leads_repeatNeeded`: `bip0030CheckNeeded` returns true exactly when the consensus rules check
    BIP30 for the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {h : BlockHeader}
  {l : List BlockHeader} {P : ChainParams} {depth : Nat}

set_option maxRecDepth 65536 in
/-- The loop goes from the node at X5 to height `t`. -/
theorem leads_repeatAncestor {post : State → Prop} (connect : Linked G.p BtcdConnectRV64.image m)
    (still : Still S.I S.start m) {t : Nat} (chain : ChainAt G S (r 5) l) (lt : t < l.length)
    (goal : r 6 = BitVec.ofNat 64 t)
    (next : ∀ q, ChainAt G S (q 5) (l.drop (l.length - 1 - t)) →
      Keeps [1, 2, 6, 10, 11, 27] q r → Leads G.p G.lib ⟨0x2f9558#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2f957c#64, r, m⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    go_run
    rw [ite_eq_right node.some]
    go_run
    rw [height_signed (by omega)] at *
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        simp only [BitVec.toNat_ofNat] at this
        omega
      refine next _ ?_ (by rv_keeps)
      simp only [List.length_cons, this, Nat.add_sub_cancel, Nat.sub_self, List.drop_zero, ↓readPut]
      exact chain
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    go_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · go_run 0x13c
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · exact up
      · exact goal
      · rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
        exact done
    go_run
    rw [skip_word (by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [count_le (by omega) (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      go_run 0x13c
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · rw [← len, List.length_drop]
        simp only [List.length_cons]
        omega
      · exact there
      · rw [List.length_drop, List.length_cons]
        omega
      · exact goal
      · rw [List.length_drop, List.drop_drop, List.length_cons] at done
        rw [step]
        convert done using 2
        omega
    · go_run 0x13c
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_
        (fun q done kept => next q ?_ (by rv_keeps)) rfl
      · exact up
      · exact goal
      · rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
        exact done

/-- What `bip0030CheckNeeded` writes. -/
abbrev neededWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551584#64, 32), (x + 8#64, 16)]

set_option maxRecDepth 65536 in
/-- The rest of the function looks at the heights and at the block that follows BIP34. -/
theorem leads_neededRest {q : Nat → Word} {heap : Memory} {a b : Word} (lib : BlockLibrary G)
    (code : ConnectCode G.p heap)
    (now : Now G S ⟨u 2, [(u 2 + 8#64, 16)], 0, start⟩ (u 2 + 18446744073709551584#64) G.deep
      (neededWrites (u 2)) (neededWrites (u 2)) [] 0 heap)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551584#64, 32))
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (chain : ChainAt G S a (h :: l)) (params : Bip34At G S b P)
    (new : ¬P.IsBip30Repeat l.length h.hash)
    (back : readLE heap (u 2 + 18446744073709551584#64) 8 = u 1)
    (top : q 2 = u 2 + 18446744073709551584#64) (thread : q 27 = G.thread)
    (at10 : q 10 = a) (at11 : q 11 = b) :
    Leads G.p G.lib ⟨0x2f9502#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectRepeatsBase, u, start⟩ [(u 2 + 8#64, 16)] 0 fun q _ =>
        q 10 = if P.Bip30Enforced l h then 1#64 else 0#64) := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
  obtain ⟨node, up, skip, work⟩ := id chain
  obtain ⟨some_, shown', own', height', low', known, hash, repeats, limit⟩ := params
  have own := node.own
  have shown := node.shown
  have height := node.height
  have low := node.low
  have some := node.some
  delta neededWrites at *
  have still := now.world.still
  have skirts := now.skirts
  have enforced : P.Bip30Enforced l h ↔ ¬(P.bip34Height < l.length ∧
      (ancestorHeaders l.length l P.bip34Height).head?.map BlockHeader.hash =
        Option.some P.bip34Hash) ∨ 1983702 ≤ l.length := by
    unfold ChainParams.Bip30Enforced
    rw [limit, and_iff_right new]
  go_run
  rw [height_signed (by omega), height_signed low'] at *
  refine leads_branch (fun early => ?_) fun late => ?_
  · rw [count_le (by omega) (by omega)] at early
    go_run
    go_return
    rw [ite_eq_left (enforced.mpr (.inl fun all => by omega))]
  rw [count_le (by omega) (by omega)] at late
  go_run
  refine leads_branch (fun far => ?_) fun near => ?_
  · rw [toInt_small (by omega)] at far
    go_run
    go_return
    rw [ite_eq_left (enforced.mpr (.inr (by omega)))]
  rw [toInt_small (by omega)] at near
  go_run
  rw [ite_eq_right known]
  go_run
  obtain _ | ⟨g, rest⟩ := l
  · simp at late
  have first := up.1
  have shown₁ := first.shown
  have own₁ := first.own
  have height₁ := first.height
  have low₁ := first.low
  rw [List.length_cons] at *
  rw [ite_eq_right first.some]
  go_run
  rw [ite_eq_right (by rw [toInt_small (by omega)]; omega)]
  go_run
  rw [height_signed (by omega), ite_eq_left ((count_le (by omega) (by omega)).mpr (by omega))]
  refine leads_repeatAncestor connect still (l := g :: rest) (t := P.bip34Height) ?_
    (by simp; omega) ?_ fun v there kept => ?_
  · exact up
  · rfl
  have at2 := kept 2 (by simp)
  have at10 := kept 10 (by simp)
  have at11 := kept 11 (by simp)
  have at27 := kept 27 (by simp)
  simp only [↓readPut] at at2 at10 at11 at27
  unfold ancestorHeaders at enforced
  rw [List.length_cons] at there
  cases below : (g :: rest).drop (rest.length + 1 - 1 - P.bip34Height) with
  | nil =>
    have := congrArg List.length below
    simp only [List.length_drop, List.length_cons, List.length_nil] at this
    omega
  | cons y ys =>
    rw [below] at there enforced
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at enforced
    have base := there.1
    have shown₂ := base.shown
    have own₂ := base.own
    clear kept there
    go_run
    rw [ite_eq_right base.some]
    go_run
    go_call lib.texts y.hash.bytes P.bip34Hash.bytes with w last same
    · rw [y.hash.2]
    · rw [y.hash.2]
      decide
    · exact base.hash
    · rw [y.hash.2, P.bip34Hash.2]
    go_run
    by_cases eq : y.hash = P.bip34Hash
    · rw [ite_eq_left (congrArg _ eq), ite_eq_right (by decide)]
      go_run
      go_return
      rw [ite_eq_right fun is => ?_]
      exact (enforced.mp is).elim (fun no => no ⟨by omega, eq⟩) fun far => by omega
    · rw [ite_eq_right fun all => eq (Subtype.ext all), ite_eq_left (by decide)]
      go_run
      go_return
      rw [ite_eq_left (enforced.mpr (.inl fun all => eq all.2))]

set_option maxRecDepth 65536 in
/-- `bip0030CheckNeeded` gets a node of the block index and the parameters of the chain. -/
theorem leads_repeatNeeded (lib : BlockLibrary G) (code : ConnectCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 16)] [] (G.deep + 32) 0)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (chain : ChainAt G S (r 10) (h :: l)) (params : Bip34At G S (r 11) P)
    (hashes : RepeatHashes G S) :
    Leads G.p G.lib ⟨btcdRV64ConnectRepeatsBase, r, m⟩
      (Returned G ⟨btcdRV64ConnectRepeatsBase, r, m⟩ [(r 2 + 8#64, 16)] 0 fun q _ =>
        q 10 = if P.Bip30Enforced l h then 1#64 else 0#64) := by
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
  obtain ⟨node, up, skip, work⟩ := id chain
  have some_ := params.some
  have repeats := params.repeats
  have limit := params.limit
  obtain ⟨shown'', own'', one, two, first, second⟩ := hashes
  have own := node.own
  have shown := node.shown
  have height := node.height
  have low := node.low
  have some := node.some
  go_start 32
  go_run
  rw [ite_eq_right some]
  go_run
  rw [ite_eq_right some_]
  go_run
  rw [height_signed (by omega)] at *
  have is : P.IsBip30Repeat l.length h.hash ↔
      l.length = 91842 ∧ h.hash = ChainParams.bip30RepeatHash91842 ∨
        l.length = 91880 ∧ h.hash = ChainParams.bip30RepeatHash91880 := by
    unfold ChainParams.IsBip30Repeat
    rw [repeats]
    simp
  have small (n : Nat) (lt : n < 2 ^ 31) : BitVec.ofNat 64 n = BitVec.ofNat 64 l.length ↔
      l.length = n := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  by_cases at₁ : l.length = 91842
  · rw [ite_eq_left ((small _ (by decide)).mpr at₁)]
    go_run
    rw [ite_eq_right one]
    go_run
    go_call lib.texts h.hash.bytes ChainParams.bip30RepeatHash91842.bytes with q heap same
    · rw [h.hash.2]
    · rw [h.hash.2]
      decide
    · exact node.hash
    · rw [h.hash.2, ChainParams.bip30RepeatHash91842.2]
    go_run
    by_cases eq : h.hash = ChainParams.bip30RepeatHash91842
    · rw [ite_eq_left (congrArg _ eq), ite_eq_right (by decide)]
      go_run
      go_return
      rw [ite_eq_right]
      exact fun all => all.elim (fun no => no.1 (is.mpr (.inl ⟨at₁, eq⟩))) fun big => by omega
    rw [ite_eq_right fun all => eq (Subtype.ext all), ite_eq_left (by decide)]
    go_run
    rw [height_signed (by omega), ite_eq_right fun all => by
      have := (small _ (by decide)).mp all
      omega]
    go_run 0xc2
    refine leads_neededRest lib ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
      connect⟩ now frame link thread chain params ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun all => (is.mp all).elim (fun yes => eq yes.2) fun other => by omega
    all_goals simp only [↓readPut, readMemory]
  rw [ite_eq_right ((small _ (by decide)).not.mpr at₁)]
  go_run
  rw [height_signed (by omega)]
  by_cases at₂ : l.length = 91880
  · rw [ite_eq_left ((small _ (by decide)).mpr at₂)]
    go_run
    rw [ite_eq_right two]
    go_run
    go_call lib.texts h.hash.bytes ChainParams.bip30RepeatHash91880.bytes with q heap same
    · rw [h.hash.2]
    · rw [h.hash.2]
      decide
    · exact node.hash
    · rw [h.hash.2, ChainParams.bip30RepeatHash91880.2]
    go_run
    by_cases eq : h.hash = ChainParams.bip30RepeatHash91880
    · rw [ite_eq_left (congrArg _ eq), ite_eq_right (by decide)]
      go_run
      go_return
      rw [ite_eq_right]
      exact fun all => all.elim (fun no => no.1 (is.mpr (.inr ⟨at₂, eq⟩))) fun big => by omega
    rw [ite_eq_right fun all => eq (Subtype.ext all), ite_eq_left (by decide)]
    go_run 0xc2
    refine leads_neededRest lib ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
      connect⟩ now frame link thread chain params ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun all => (is.mp all).elim (fun other => by omega) fun yes => eq yes.2
    all_goals simp only [↓readPut, readMemory]
  rw [ite_eq_right ((small _ (by decide)).not.mpr at₂)]
  go_run 0xc2
  refine leads_neededRest lib ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩,
    connect⟩ (now.stores (by region)) frame link thread chain params ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun all => (is.mp all).elim (fun other => by omega) fun other => by omega
  all_goals simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
