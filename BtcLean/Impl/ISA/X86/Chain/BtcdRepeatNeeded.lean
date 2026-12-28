import BtcLean.Impl.ISA.RV64.Chain.Go.Bip34At
import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import BtcLean.Impl.ISA.X86.Chain.BtcdSequenceNode
import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.X86.Chain.Go.Compare
import BtcLean.Impl.ISA.X86.Chain.Go.RepeatHashes
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls

/-!
  # Whether BIP30 applies to a block in btcd on x86-64

  Checked claims:
  * `leads_repeatAncestor`: the loop finds the ancestor at any height.
  * `leads_repeatNeeded`: `bip0030CheckNeeded` returns true exactly when the consensus rules check
    BIP30 for the block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Bip34At ChainAt Given Now skipHeight skipHeight_lt)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {l : List BlockHeader} {P : ChainParams} {n : Nat} {g g₀ f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop goes from the node in RDX to height `t`. -/
theorem leads_repeatAncestor {post : State → Prop} (code : Linked G.p BtcdConnectAMD64.image m)
    (still : Still S.I S.start m) {t : Nat} (chain : ChainAt G.base S (r 2) l) (lt : t < l.length)
    (goal : r 6 = BitVec.ofNat 64 t) (forward : Forward r)
    (next : ∀ q g, ChainAt G.base S (q 0) (l.drop (l.length - 1 - t)) →
      Keeps [3, 4, 5, 14, 46, 47] q r → Forward q →
      Leads G.p G.lib ⟨0x7c8d35#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c8d57#64, r, f, m, fs⟩ post := by
  induction len : l.length using Nat.strongRecOn generalizing l r f with
  | _ k ih =>
    obtain _ | ⟨head, rest⟩ := l
    · cases lt
    obtain ⟨node, up, skip, work⟩ := id chain
    have own := node.own
    have shown : Shown (reads G.p) 8 (r 2, 120) := node.shown
    have height := node.height
    have low := node.low
    rw [List.length_cons] at lt
    xgo_run
    rw [ite_eq_right node.some]
    xgo_run
    simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)]
    refine leads_branch (fun found => ?_) fun other => ?_
    · have : rest.length = t := by
        have := congrArg BitVec.toNat found
        rwa [toNat_small32 (by omega), toNat_small32 (by omega)] at this
      xgo_run 277
      refine next _ _ ?_ (by x_keeps) (by x_side)
      simp only [List.length_cons, this, Nat.add_sub_cancel, Nat.sub_self, List.drop_zero, ↓readPut]
      exact chain
    have above : t < rest.length := by
      have : rest.length ≠ t := fun same => other (by rw [same])
      omega
    have step : (head :: rest).length - 1 - t = rest.length - t := by simp
    have behind : rest.drop (rest.length - 1 - t) =
        (head :: rest).drop ((head :: rest).length - 1 - t) := by
      rw [step, show rest.length - t = rest.length - 1 - t + 1 by omega, List.drop_succ_cons]
    xgo_run
    refine leads_branch (fun none => ?_) fun ancestor => ?_
    · xgo_run 311
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear => next q g (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal
    xgo_run
    simp only [less_one, narrow_ofNat, less_one_of (show rest.length < 2 ^ 32 by omega),
      BitVec.and_comm (BitVec.ofNat 32 rest.length - 1#32),
      skip_bits_swap (show rest.length < 2 ^ 31 by omega)]
    have below := skipHeight_lt (n := rest.length) (by omega)
    refine leads_branch (fun jump => ?_) fun stay => ?_
    · rw [toInt_small32 (by omega), toInt_small32 (by omega)] at jump
      have at_ := skip.resolve_left ancestor
      have there := chain.drop (k := rest.length - skipHeight rest.length) (by simp; omega)
      xgo_run 311
      refine ih _ ?_ (l := (head :: rest).drop (rest.length - skipHeight rest.length)) ?_ ?_ ?_
        (by x_side) (fun q g done kept clear => next q g ?_ (by x_keeps) clear) rfl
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
    · xgo_run 311
      refine ih rest.length (by rw [← len]; simp) (l := rest) ?_ above ?_ (by x_side)
        (fun q g done kept clear => next q g (behind ▸ done) (by x_keeps) clear) rfl
      · exact up
      · exact goal

set_option maxRecDepth 65536 in
/-- The rest of the function looks at the heights and at the block that follows BIP34. -/
theorem leads_neededRest (lib : BlockLibrary G)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] [] (G.deep + 40) 0)
    (chain : ChainAt G.base S (r 0) (h :: l)) (params : Bip34At G.base S (r 3) P)
    (new : ¬P.IsBip30Repeat l.length h.hash) (mid : Midway G 32 r m q heap)
    (code : ConnectCode G heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16)], 0, m⟩ (r 4 + 18446744073709551576#64) G.deep
      [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 16)]
      [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 16), (r 4, 8)] [] 0 heap)
    (at0 : q 0 = r 0) (at3 : q 3 = r 3) :
    Leads G.p G.lib ⟨0x7c8ce8#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectRepeatsBase, r, g₀, m, fs⟩ [(r 4 + 8#64, 16)] 0 fun q _ =>
        q 0 = if P.Bip30Enforced l h then 1#64 else 0#64) := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
  obtain ⟨node, up, skip, work⟩ := id chain
  obtain ⟨some_, shown', own', height', low', known, hash, repeats, limit⟩ := params
  have own := node.own
  have shown : Shown (reads G.p) 8 (r 0, 120) := node.shown
  have height := node.height
  have low := node.low
  have enforced : P.Bip30Enforced l h ↔ ¬(P.bip34Height < l.length ∧
      (ancestorHeaders l.length l P.bip34Height).head?.map BlockHeader.hash =
        Option.some P.bip34Hash) ∨ 1983702 ≤ l.length := by
    unfold ChainParams.Bip30Enforced
    rw [limit, and_iff_right new]
  replace shown' : Shown (reads G.p) 8 _ := shown'
  xgo_resume 32
  xgo_run
  simp only [narrow_ofNat]
  refine leads_branch (fun early => ?_) fun late => ?_
  · rw [toInt_small32 (by omega), toInt_small32 (by omega)] at early
    xgo_run
    xgo_return
    rw [ite_eq_left (enforced.mpr (.inl fun all => by omega))]
  rw [toInt_small32 (by omega), toInt_small32 (by omega)] at late
  xgo_run
  refine leads_branch (fun far => ?_) fun near => ?_
  · rw [toInt_small32 (by omega)] at far
    xgo_run
    xgo_return
    rw [ite_eq_left (enforced.mpr (.inr (by omega)))]
  rw [toInt_small32 (by omega)] at near
  xgo_run
  rw [ite_eq_right known]
  xgo_run
  obtain _ | ⟨g, rest⟩ := l
  · simp at late
  have first := up.1
  have shown₁ : Shown (reads G.p) 8 _ := first.shown
  have own₁ := first.own
  have height₁ := first.height
  have low₁ := first.low
  rw [List.length_cons] at *
  rw [ite_eq_right first.some]
  xgo_run
  rw [ite_eq_right (by rw [toInt_small32 (by omega)]; omega)]
  xgo_run
  simp only [narrow_ofNat]
  rw [ite_eq_left (by rw [toInt_small32 (by omega), toInt_small32 (by omega)]; omega)]
  refine leads_repeatAncestor connect still (l := g :: rest) (t := P.bip34Height) ?_
    (by simp; omega) ?_ (by x_side) fun v g' there kept clear => ?_
  · exact up
  · simp only [↓readPut]
    exact (wide_small (by omega))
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
    have shown₂ : Shown (reads G.p) 8 (v 0, 120) := base.shown
    have own₂ := base.own
    have at3 := kept 3 (by simp)
    have at4 := kept 4 (by simp)
    have at5 := kept 5 (by simp)
    have at14 := kept 14 (by simp)
    simp only [↓readPut] at at3 at4 at5 at14
    xgo_run
    rw [ite_eq_right base.some]
    xgo_run
    xgo_call lib.texts y.hash.bytes P.bip34Hash.bytes with w last same
    · rw [y.hash.2]
    · rw [y.hash.2]
      decide
    · exact base.hash
    · rw [y.hash.2, P.bip34Hash.2]
    xgo_run
    by_cases eq : y.hash = P.bip34Hash
    · rw [ite_eq_left (congrArg _ eq)] at same
      rw [ite_eq_right (by rw [same]; decide)]
      xgo_run
      xgo_return
      rw [ite_eq_right fun is => ?_]
      exact (enforced.mp is).elim (fun no => no ⟨by omega, eq⟩) fun far => by omega
    · rw [ite_eq_right fun all => eq (Subtype.ext all)] at same
      rw [ite_eq_left same]
      xgo_run
      xgo_return
      rw [ite_eq_left (enforced.mpr (.inl fun all => eq all.2))]

set_option maxRecDepth 65536 in
/-- The rest of `bip0030CheckNeeded` for a block that is not the first repeated
block. -/
theorem leads_neededSecond (lib : BlockLibrary G)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] [] (G.deep + 40) 0)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (chain : ChainAt G.base S (r 0) (h :: l)) (params : Bip34At G.base S (r 3) P)
    (hashes : RepeatHashes G S)
    (other : ¬(l.length = 91842 ∧ h.hash = ChainParams.bip30RepeatHash91842))
    (mid : Midway G 32 r m q heap) (code : ConnectCode G heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16)], 0, m⟩ (r 4 + 18446744073709551576#64) G.deep
      [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 16)]
      [(r 4 + 18446744073709551576#64, 40), (r 4 + 8#64, 16), (r 4, 8)] [] 0 heap)
    (spill : readLE heap (r 4 + 8#64) 8 = r 0) (spill₂ : readLE heap (r 4 + 16#64) 8 = r 3)
    (at0 : q 0 = r 0) (at3 : q 3 = r 3) :
    Leads G.p G.lib ⟨0x7c8c98#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectRepeatsBase, r, g₀, m, fs⟩ [(r 4 + 8#64, 16)] 0 fun q _ =>
        q 0 = if P.Bip30Enforced l h then 1#64 else 0#64) := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
  obtain ⟨node, up, skip, work⟩ := id chain
  have repeats := params.repeats
  have limit := params.limit
  obtain ⟨shown'', own'', one, two, first, second⟩ := hashes
  have own := node.own
  have shown : Shown (reads G.p) 8 (r 0, 120) := node.shown
  have height := node.height
  have low := node.low
  have some := node.some
  replace shown'' : Shown (reads G.p) 8 _ := shown''
  have spans : Shown (reads G.p) 8 (r 4 + 8#64, 16) := args.toShown
  have is : P.IsBip30Repeat l.length h.hash ↔
      l.length = 91880 ∧ h.hash = ChainParams.bip30RepeatHash91880 := by
    unfold ChainParams.IsBip30Repeat
    rw [repeats]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    exact or_iff_right other
  have small : BitVec.ofNat 32 l.length = 91880#32 ↔ l.length = 91880 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  xgo_resume 32
  xgo_run
  simp only [narrow_ofNat]
  by_cases at₂ : l.length = 91880
  · rw [ite_eq_left (small.mpr at₂)]
    xgo_run
    rw [ite_eq_right two]
    xgo_run
    xgo_call lib.texts h.hash.bytes ChainParams.bip30RepeatHash91880.bytes with w last same
    · rw [h.hash.2]
    · rw [h.hash.2]
      decide
    · exact node.hash
    · rw [h.hash.2, ChainParams.bip30RepeatHash91880.2]
    xgo_run
    have byte : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (w 0))) =
        BitVec.setWidth 8 (w 0) := by
      simp [BitVec.setWidth_setWidth_of_le]
    rw [byte]
    by_cases eq : h.hash = ChainParams.bip30RepeatHash91880
    · rw [ite_eq_left (congrArg _ eq)] at same
      rw [ite_eq_right (by rw [same]; decide)]
      xgo_run
      xgo_return
      rw [ite_eq_right fun enforced => ?_]
      unfold ChainParams.Bip30Enforced at enforced
      rw [limit] at enforced
      exact enforced.elim (fun first => first.1 (is.mpr ⟨at₂, eq⟩)) fun far => by omega
    · rw [ite_eq_right fun all => eq (Subtype.ext all)] at same
      rw [ite_eq_left same]
      xgo_run 200
      refine leads_neededRest lib ready chain params (fun all => eq (is.mp all).2)
        ?_ ?_ ?_ ?_ ?_
      · xgo_midway
      · exact ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩
      · assumption
      · simp only [↓readPut]
      · simp only [↓readPut]
  · rw [ite_eq_right (small.not.mpr at₂)]
    xgo_run 200
    refine leads_neededRest lib ready chain params (fun all => at₂ (is.mp all).1) ?_ ?_ ?_ ?_ ?_
    · xgo_midway
    · exact ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩
    · assumption
    · simp only [↓readPut]
    · simp only [↓readPut]

set_option maxRecDepth 65536 in
/-- `bip0030CheckNeeded` gets a node of the block index and the parameters of the chain. -/
theorem leads_repeatNeeded (lib : BlockLibrary G) (code : ConnectCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 16)] [] (G.deep + 40) 0)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (chain : ChainAt G.base S (r 0) (h :: l)) (params : Bip34At G.base S (r 3) P)
    (hashes : RepeatHashes G S) :
    Leads G.p G.lib ⟨btcdAMD64ConnectRepeatsBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64ConnectRepeatsBase, r, g, m, fs⟩ [(r 4 + 8#64, 16)] 0 fun q _ =>
        q 0 = if P.Bip30Enforced l h then 1#64 else 0#64) := by
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
  obtain ⟨node, up, skip, work⟩ := id chain
  have some_ := params.some
  have repeats := params.repeats
  have limit := params.limit
  obtain ⟨shown'', own'', one, two, first, second⟩ := hashes
  have own := node.own
  have shown : Shown (reads G.p) 8 (r 0, 120) := node.shown
  have spans : Shown (reads G.p) 8 (r 4 + 8#64, 16) := args.toShown
  have spans₂ := args.write
  have height := node.height
  have low := node.low
  have some := node.some
  have is : P.IsBip30Repeat l.length h.hash ↔
      l.length = 91842 ∧ h.hash = ChainParams.bip30RepeatHash91842 ∨
        l.length = 91880 ∧ h.hash = ChainParams.bip30RepeatHash91880 := by
    unfold ChainParams.IsBip30Repeat
    rw [repeats]
    simp
  have small (n : Nat) (lt : n < 2 ^ 31) : BitVec.ofNat 32 l.length = BitVec.ofNat 32 n ↔
      l.length = n := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  xgo_start 32
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  rw [ite_eq_right some_]
  xgo_run
  simp only [narrow_ofNat]
  by_cases at₁ : l.length = 91842
  · rw [ite_eq_left ((small _ (by decide)).mpr at₁)]
    xgo_run
    rw [ite_eq_right one]
    xgo_run
    xgo_call lib.texts h.hash.bytes ChainParams.bip30RepeatHash91842.bytes with w last same
    · rw [h.hash.2]
    · rw [h.hash.2]
      decide
    · exact node.hash
    · rw [h.hash.2, ChainParams.bip30RepeatHash91842.2]
    xgo_run
    have byte : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (w 0))) =
        BitVec.setWidth 8 (w 0) := by
      simp [BitVec.setWidth_setWidth_of_le]
    rw [byte]
    by_cases eq : h.hash = ChainParams.bip30RepeatHash91842
    · rw [ite_eq_left (congrArg _ eq)] at same
      rw [ite_eq_right (by rw [same]; decide)]
      xgo_run
      xgo_return
      rw [ite_eq_right fun enforced => ?_]
      unfold ChainParams.Bip30Enforced at enforced
      rw [limit] at enforced
      exact enforced.elim (fun first => first.1 (is.mpr (.inl ⟨at₁, eq⟩))) fun far => by omega
    · rw [ite_eq_right fun all => eq (Subtype.ext all)] at same
      rw [ite_eq_left same]
      refine leads_neededSecond lib ready args chain params
        ⟨shown'', own'', one, two, first, second⟩ (fun all => eq all.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · xgo_midway
      · exact ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩
      · assumption
      · rw [read_spares spares (r := (r 4 + 8#64, 16)) (by region) (by simp)
          (fun _ own => nomatch own)]
        simp only [readMemory]
      · rw [read_spares spares (r := (r 4 + 8#64, 16)) (by region) (by simp)
          (fun _ own => nomatch own)]
        simp only [readMemory]
      · simp only [↓readPut]
      · simp only [↓readPut]
  rw [ite_eq_right ((small _ (by decide)).not.mpr at₁)]
  xgo_run 120
  have after := now.stores (m' := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
    (Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551608#64) (r 5)) (r 4 + 8#64) (r 0))
    (r 4 + 16#64) (r 3)) (by region)
  refine leads_neededSecond lib ready args chain params ⟨shown'', own'', one, two, first, second⟩
    (fun all => at₁ all.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · xgo_midway
  · exact ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩
  · exact after
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [↓readPut]
  · simp only [↓readPut]

end BtcLean.Impl.ISA.X86.Chain
