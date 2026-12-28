import BtcLean.Impl.ISA.BlockImages.BtcdFlagsAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdFastAdd
import BtcLean.Impl.ISA.X86.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.X86.Chain.BtcdViewNode
import BtcLean.Impl.ISA.X86.Chain.Go.Compare
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # btcd's canFastAdd on x86-64

  btcd does not check the scripts of a block that its best header chain has below a checkpoint.

  Checked claims:
  * `leads_btcdCanFastAdd`: the function returns one if the block has a fast add, and zero
    otherwise. It releases its locks.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CheckpointsAt Given IndexAt IndexView NodeAt TreeAt ViewAt
  back keyAt hashKey hashKey_at key_same statusOf)
open BtcLean.Impl.ISA.RV64.Chain (FastAddable fastWrites height_signed)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : IndexView} {r : Nat → Word} {m : Memory} {t : Word}
  {best : List BlockHeader} {points : List (Nat × Hash256)} {g : Flags} {fs : Word}

variable {u q : Nat → Word} {heap start : Memory} {a lock : Word} {head₁ : BlockHeader}
  {claim : (Nat → Word) → Memory → Prop} {height : Nat}

/-- The ranges that `canFastAdd` writes besides its frame. -/
local notation "fast" => fastWrites (u 4) lock (S.data (u 0 + 176#64))

set_option maxRecDepth 65536 in
/-- The loop looks for a checkpoint from the number `i` on. -/
private theorem leads_fastLoop (bytes : BlockLibrary G)
    (view : ViewAt G.base S (S.data (u 0 + 176#64)) t best)
    (checkpoints : CheckpointsAt G.base S (u 0) points) (node : NodeAt G.base S a head₁ height)
    (field : Shown (reads G.p) 8 (u 0 + 176#64, 8)) (field' : Within S.I (u 0 + 176#64, 8))
    (ready : Ready G S u start fast [(u 3, 32)] (G.deep + 48 + 80) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 16))
    (held : Owned (reads G.p) (writes G.p) 4 (S.data (u 0 + 176#64), 4))
    (apart : Away (lock, 4) [(S.data (u 0 + 176#64), 4)])
    (apart' : Away (u 4 + 8#64, 16) [(lock, 4), (S.data (u 0 + 176#64), 4)]) (left : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g' : Flags) (heap : Memory),
      left = points.length - i → i ≤ points.length →
    Linked G.p BtcdFlagsAMD64.image heap → Linked G.p BtcdViewAMD64.image heap →
    Midway G 72 u start q heap →
    RV64.Go.Now G.base S ⟨u 4, fast, 0, start⟩ (u 4 + 18446744073709551536#64) (G.deep + 48)
      ((u 4 + 18446744073709551536#64, 80) :: fast)
      [(u 4 + 18446744073709551536#64, 80), (u 4 + 8#64, 16), (lock, 4),
        (S.data (u 0 + 176#64), 4), (u 4, 8), (u 3, 32)] [] 0 heap →
    readLE heap (S.data (u 0 + 176#64)) 4 = 0#64 → readLE heap lock 4 = 0#64 →
    readLE heap (u 4 + 18446744073709551576#64) 8 = BitVec.ofNat 64 points.length →
    readLE heap (u 4 + 18446744073709551584#64) 8 = a →
    readLE heap (u 4 + 8#64) 8 = u 0 →
    q 0 = BitVec.ofNat 64 i → q 1 = u 0 → q 2 = S.data (u 0) + BitVec.ofNat 64 (16 * i) →
    q 6 = BitVec.ofNat 64 points.length → q 7 = a →
    (∀ (x : Word) q heap, q 0 = x →
      (CheckpointAbove (points.drop i) best height → x = 1#64) →
      (¬CheckpointAbove (points.drop i) best height → x = 0#64) →
      readLE heap (S.data (u 0 + 176#64)) 4 = 0#64 → readLE heap lock 4 = 0#64 → claim q heap) →
    Leads G.p G.lib ⟨8107552#64, q, g', heap, fs⟩
      (Returned G ⟨btcdAMD64FlagsFastAddBase, u, g, start, fs⟩ fast 0 claim) := by
  have few := checkpoints.few
  have own := node.own
  have shown : Shown (reads G.p) _ _ := node.shown
  have height_ := node.height
  have low := node.low
  unfold fastWrites at ready ⊢
  induction left with
  | zero =>
    intro i q g' heap eq le code views mid now free free' at_len at_node chain_ at0 at1 at2 at6 at7
      done
    have all : points.length ≤ i := by omega
    have none : ¬CheckpointAbove (points.drop i) best height := by
      rw [List.drop_eq_nil_of_le all]
      rintro ⟨_, mem, -⟩
      cases mem
    have ready' := ready
    xgo_resume 72
    xgo_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run
    xgo_return
    refine done 0#64 _ _ ?g₁ (fun yes => absurd yes none) (fun _ => rfl) ?g₂ ?g₃
    case g₁ => simp only [↓readPut]
    all_goals simp only [readMemory]
  | succ left ih =>
    intro i q g' heap eq le code views mid now free free' at_len at_node chain_ at0 at1 at2 at6 at7
      done
    have lt : i < points.length := by omega
    have height_i := checkpoints.height i lt
    have low_i : points[i].1 < 2 ^ 31 := checkpoints.low _ (List.getElem_mem lt)
    have cell : Part (S.data (u 0) + BitVec.ofNat 64 (16 * i), 4)
        (S.data (u 0), 16 * points.length) :=
      Part.at_ (s := (S.data (u 0), 16 * points.length)) _ _
        (by rw [BitVec.toNat_ofNat]; dsimp only; omega)
    have inner := checkpoints.inner
    have cells : Shown (reads G.p) _ _ := checkpoints.cells
    have ready' := ready
    xgo_resume 72
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run
    rw [narrow_ofNat, narrow_ofNat, toInt_small32 low_i, toInt_small32 (by omega : height < 2 ^ 31)]
    have split : points.drop i = points[i] :: points.drop (i + 1) := List.drop_eq_getElem_cons lt
    have step : CheckpointAbove (points.drop i) best height ↔
        (height ≤ points[i].1 ∧
            ∃ hd, best.reverse[points[i].1]? = some hd ∧ hd.hash = points[i].2) ∨
          CheckpointAbove (points.drop (i + 1)) best height := by
      rw [split]
      simp only [CheckpointAbove, List.exists_mem_cons_iff]
    refine leads_branch (fun below => ?_) fun above => ?_
    · have other : CheckpointAbove (points.drop i) best height ↔
          CheckpointAbove (points.drop (i + 1)) best height := by
        rw [step]
        exact or_iff_right fun h => by omega
      xgo_run 160
      refine ih (i + 1) _ _ _ (by omega) (by omega) code views (by xgo_midway) now free free'
        at_len at_node chain_ ?a0 ?a1 ?a2 ?a6 ?a7
        (fun x q heap at_ yes no => done x q heap at_ (fun c => yes (other.mp c))
          (fun c => no fun c' => c (other.mpr c')))
      case a0 => simp only [↓readPut, BitVec.ofNat_add]
      case a2 => simp only [↓readPut, Nat.mul_add, BitVec.ofNat_add, Nat.mul_one]
      all_goals simp only [↓readPut, *]
    · have next : ∀ (w : Nat → Word) (g₁ : Flags) (last : Memory),
          Linked G.p BtcdFlagsAMD64.image last → Linked G.p BtcdViewAMD64.image last →
          Midway G 72 u start w last →
          RV64.Go.Now G.base S ⟨u 4, [(u 4 + 8#64, 16), (lock, 4), (S.data (u 0 + 176#64), 4)], 0,
              start⟩ (u 4 + 18446744073709551536#64) (G.deep + 48)
            [(u 4 + 18446744073709551536#64, 80), (u 4 + 8#64, 16), (lock, 4),
              (S.data (u 0 + 176#64), 4)]
            [(u 4 + 18446744073709551536#64, 80), (u 4 + 8#64, 16), (lock, 4),
              (S.data (u 0 + 176#64), 4), (u 4, 8), (u 3, 32)] [] 0 last →
          readLE last (S.data (u 0 + 176#64)) 4 = 0#64 → readLE last lock 4 = 0#64 →
          readLE last (u 4 + 18446744073709551568#64) 8 = BitVec.ofNat 64 i →
          readLE last (u 4 + 18446744073709551592#64) 8 =
            S.data (u 0) + BitVec.ofNat 64 (16 * i) →
          readLE last (u 4 + 18446744073709551576#64) 8 = BitVec.ofNat 64 points.length →
          readLE last (u 4 + 18446744073709551584#64) 8 = a →
          readLE last (u 4 + 8#64) 8 = u 0 →
          (CheckpointAbove (points.drop i) best height ↔
            CheckpointAbove (points.drop (i + 1)) best height) →
          Leads G.p G.lib ⟨8107632#64, w, g₁, last, fs⟩
            (Returned G ⟨btcdAMD64FlagsFastAddBase, u, g, start, fs⟩
              [(u 4 + 8#64, 16), (lock, 4), (S.data (u 0 + 176#64), 4)] 0 claim) := by
        intro w g₁ last code views mid now free free' at_i at_ptr at_len at_node chain_ other
        have ready' := ready
        xgo_resume 72
        xgo_run 160
        refine ih (i + 1) _ _ _ (by omega) (by omega) code views (by xgo_midway) now ?e₁ ?e₂ ?e₃
          ?e₄ ?e₅ ?b0 ?b1 ?b2 ?b6 ?b7
          (fun x q heap at_ yes no => done x q heap at_ (fun c => yes (other.mp c))
            (fun c => no fun c' => c (other.mpr c')))
        case b0 => simp only [↓readPut, BitVec.ofNat_add]
        case b2 =>
          simp only [↓readPut, Nat.mul_add, BitVec.ofNat_add, Nat.mul_one]
        all_goals simp only [↓readPut, *]
      xgo_run
      xgo_call leads_viewNode (h := points[i].1) (t := t) (l := best) views with
        q₂ heap₂ ⟨found₀, free₂⟩
      · rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
      have data : readLE S.start (u 0 + 176#64) 8 = S.data (u 0 + 176#64) := rfl
      simp only [data] at *
      xgo_run
      by_cases inside : points[i].1 < best.length
      · rw [ite_eq_left inside]
        have k_lt : best.length - 1 - points[i].1 < best.length := by omega
        have chain := view.chain.drop (Nat.le_of_lt k_lt)
        rw [List.drop_eq_getElem_cons k_lt] at chain
        have found := chain.1
        rw [ite_eq_right found.some]
        have ptr_some : readLE S.start
            (S.data (u 0) + (BitVec.ofNat 64 (16 * i) + 8#64)) 8 ≠ 0#64 := by
          rw [← BitVec.ofNat_add]
          exact checkpoints.some i lt
        xgo_run
        rw [ite_eq_right ptr_some]
        xgo_run
        xgo_call bytes.texts (best[best.length - 1 - points[i].1]'k_lt).hash.bytes
          points[i].2.bytes with q₃ heap₃ eq
        · rw [(best[best.length - 1 - points[i].1]'k_lt).hash.property]
        · rw [(best[best.length - 1 - points[i].1]'k_lt).hash.property]
          omega
        · rw [ite_eq_left inside]
          exact found.hash
        · rw [← BitVec.ofNat_add]
          exact checkpoints.hash i lt
        · rw [points[i].2.property, (best[best.length - 1 - points[i].1]'k_lt).hash.property]
        have found_at : best.reverse[points[i].1]? =
            some (best[best.length - 1 - points[i].1]'k_lt) := by
          rw [List.getElem?_reverse inside, List.getElem?_eq_getElem k_lt]
        xgo_run
        rw [eq]
        by_cases same : (best[best.length - 1 - points[i].1]'k_lt).hash.bytes = points[i].2.bytes
        · rw [ite_eq_left same, ite_eq_right (show ¬(1#8 : BitVec 8) = 0#8 by decide)]
          have yes : CheckpointAbove (points.drop i) best height :=
            step.mpr (.inl ⟨by omega, _, found_at, Subtype.ext same⟩)
          xgo_run
          xgo_return
          refine done 1#64 _ _ ?m₁ (fun _ => rfl) (fun no => absurd yes no) ?m₂ ?m₃
          case m₁ => simp only [↓readPut]
          all_goals simp only [readMemory]
        · rw [ite_eq_right same, ite_eq_left rfl]
          have other : CheckpointAbove (points.drop i) best height ↔
              CheckpointAbove (points.drop (i + 1)) best height := by
            rw [step]
            refine or_iff_right fun ⟨_, hd, at_hd, hashes⟩ => ?_
            rw [found_at] at at_hd
            cases at_hd
            exact same (congrArg (·.val) hashes)
          refine next _ _ _ code views (by xgo_midway) now ?p₁ ?p₂ ?p₃ ?p₄ ?p₅ ?p₆ ?p₇ other
          all_goals simp only [readMemory, *]
      · rw [ite_eq_right inside, ite_eq_left rfl]
        have other : CheckpointAbove (points.drop i) best height ↔
            CheckpointAbove (points.drop (i + 1)) best height := by
          rw [step]
          refine or_iff_right fun ⟨_, hd, eq, _⟩ => ?_
          rw [List.getElem?_eq_none (by simpa using inside)] at eq
          cases eq
        refine next _ _ _ code views (by xgo_midway) now ?n₁ ?n₂ ?n₃ ?n₄ ?n₅ ?n₆ ?n₇ other
        all_goals simp only [readMemory, *]

set_option maxRecDepth 65536 in
/-- The function says whether the block with the hash `H`, which is at RBX, has a fast add. The
BlockChain is at RAX. -/
theorem leads_btcdCanFastAdd {f : List (BitVec 8) → Word} {n : Nat}
    {T : Hash256 → List BlockHeader} {H : Hash256}
    (lib : IndexLibrary G V) (bytes : BlockLibrary G)
    (code : Linked G.p BtcdFlagsAMD64.image m) (indexes : Linked G.p BtcdIndexAMD64.image m)
    (views : Linked G.p BtcdViewAMD64.image m)
    (field : Shown (reads G.p) 8 (r 0 + 160#64, 8)) (field' : Within S.I (r 0 + 160#64, 8))
    (head : Shown (reads G.p) 8 (r 0 + 176#64, 8)) (head' : Within S.I (r 0 + 176#64, 8))
    (index : IndexAt G.base V S (S.data (r 0 + 160#64)) f n) (tree : TreeAt G.base S f T)
    (view : ViewAt G.base S (S.data (r 0 + 176#64)) t best)
    (checkpoints : CheckpointsAt G.base S (r 0) points)
    (ready : Ready G S r m
      (fastWrites (r 4) (S.data (r 0 + 160#64) + 40#64) (S.data (r 0 + 176#64))) [(r 3, 32)]
      (G.deep + 48 + 80) 0)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (lock : Owned (reads G.p) (writes G.p) 4 (S.data (r 0 + 160#64) + 40#64, 4))
    (lock' : Owned (reads G.p) (writes G.p) 4 (S.data (r 0 + 176#64), 4))
    (free : readLE m (S.data (r 0 + 160#64) + 40#64) 4 = 0#64)
    (free' : readLE m (S.data (r 0 + 176#64)) 4 = 0#64)
    (key : Shown (reads G.p) 1 (r 3, 32)) (at_ : Symbolic.Bytes m (r 3) H.bytes) :
    Leads G.p G.lib ⟨btcdAMD64FlagsFastAddBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64FlagsFastAddBase, r, g, m, fs⟩
        (fastWrites (r 4) (S.data (r 0 + 160#64) + 40#64) (S.data (r 0 + 176#64))) 0
        fun q heap => (FastAddable S f T H t best points → q 0 = 1#64) ∧
          (¬FastAddable S f T H t best points → q 0 = 0#64) ∧
          readLE heap (S.data (r 0 + 160#64) + 40#64) 4 = 0#64 ∧
          readLE heap (S.data (r 0 + 176#64)) 4 = 0#64) := by
  have own₁ := checkpoints.own
  have shown₁ : Shown (reads G.p) _ _ := checkpoints.shown
  have size := checkpoints.size
  unfold fastWrites at ready ⊢
  have apart : Away (S.data (r 0 + 160#64) + 40#64, 4) [(S.data (r 0 + 176#64), 4)] :=
    fun s mem => ready.separate.2.1 s (List.mem_append_left _ mem)
  have apart' : Away (r 4 + 8#64, 16)
      [(S.data (r 0 + 160#64) + 40#64, 4), (S.data (r 0 + 176#64), 4)] :=
    fun s mem => ready.separate.1 s (List.mem_append_left _ mem)
  have ready₀ := ready
  xgo_start 72
  xgo_run
  xgo_call leads_indexLookup (n := n) (f := f) lib indexes with q heap ⟨node, free₁⟩
  generalize key_ : keyAt _ (r 3) 32 = k at node
  have keys : k = hashKey H := key_ ▸ (key_same (by region)).trans (hashKey_at at_)
  rw [keys] at node
  clear key_ keys
  have chain := tree.chain H
  have status := tree.status H
  unfold FastAddable statusOf
  generalize f (hashKey H) = a at node chain status ⊢
  xgo_run
  refine leads_branch (fun isNil => ?_) fun isNode => ?_
  · have nil := chain.nil_iff.mp isNil
    have no : ¬∃ h rest, T H = h :: rest ∧ rest.length < best.length ∧
        back S t (best.length - 1 - rest.length) = a ∧
        readLE S.start (a + 112#64) 1 &&& 12#64 = 0#64 ∧
        CheckpointAbove points best rest.length := by
      rintro ⟨h, rest, eq, -⟩
      rw [nil] at eq
      cases eq
    xgo_run
    xgo_return
    refine ⟨fun yes => absurd yes no, fun _ => ?_, ?_, ?_⟩
    · simp only []
    all_goals simp only [readMemory]
  · have known := chain.nil_iff.not.mp isNode
    obtain ⟨head₁, rest, eq⟩ := List.exists_cons_of_ne_nil known
    rw [eq] at chain
    xgo_run
    xgo_call leads_viewContains (head := head₁) (rest := rest) (t := t) (l := best) views with
      q₂ heap₂ ⟨has, free₂⟩
    xgo_run
    rw [flip_byte, has]
    by_cases contained : rest.length < best.length ∧
        back S t (best.length - 1 - rest.length) = a
    · rw [ite_eq_left contained, ite_eq_left (show (1#8 ^^^ 1#8) = 0#8 by decide)]
      have top_node := chain.1
      have bits' : Shown (reads G.p) 1 (a + 112#64, 1) :=
        ⟨Nat.mod_one _, top_node.shown.read.field 112 1 (by omega)⟩
      xgo_run
      xgo_call leads_indexStatus indexes with q₃ heap₃ ⟨state, free₃⟩
      · exact status (by rw [eq]; simp)
      xgo_run
      have bits8 (x : Word) :
          BitVec.setWidth 8 x &&& 12#8 = 0#8 ↔ x &&& 12#64 = 0#64 := by
        have small : (x &&& 12#64).toNat ≤ 12 := by
          rw [BitVec.toNat_and]
          exact Nat.and_le_right
        rw [show 12#8 = BitVec.setWidth 8 12#64 from rfl, ← BitVec.setWidth_and]
        refine ⟨fun h => BitVec.eq_of_toNat_eq ?_, fun h => by rw [h]; rfl⟩
        have low := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at low
        exact low
      refine leads_branch (fun good => ?_) fun bad => ?_
      · rw [bits8] at good
        xgo_run 160
        refine leads_fastLoop (u := r) (start := m) (a := a) (head₁ := head₁)
          (height := rest.length)
          (lock := S.data (r 0 + 160#64) + 40#64) bytes view checkpoints chain.1 head head' ready₀
          spill lock' apart apart' points.length 0 _ _ _ rfl (Nat.zero_le _) code views
          (by xgo_midway) (now.stores (by region)) ?z₁ ?z₂ ?z₃ ?z₄ ?z₅ ?y₀ ?y₁ ?y₂ ?y₆ ?y₇ ?done
        case done =>
          intro x q heap at_ yes no free_v free_l
          rw [List.drop_zero] at yes no
          refine ⟨fun y => ?_, fun y => ?_, free_l, free_v⟩
          · obtain ⟨h', rest', eq', -, -, -, above⟩ := y
            rw [eq] at eq'
            cases eq'
            exact at_.trans (yes above)
          · exact at_.trans (no fun above =>
              y ⟨head₁, rest, eq, contained.1, contained.2, good, above⟩)
        case y₂ =>
          simp only [↓readPut]
          exact (BitVec.add_zero _).symm
        all_goals simp only [readMemory, ↓readPut, *]
      · rw [bits8] at bad
        have no : ¬∃ h rest, T H = h :: rest ∧ rest.length < best.length ∧
            back S t (best.length - 1 - rest.length) = a ∧
            readLE S.start (a + 112#64) 1 &&& 12#64 = 0#64 ∧
            CheckpointAbove points best rest.length := by
          rintro ⟨_, _, -, -, -, fine, -⟩
          exact bad fine
        xgo_run
        xgo_return
        refine ⟨fun yes => absurd yes no, fun _ => ?_, ?_, ?_⟩
        · simp only []
        all_goals simp only [readMemory]
    · rw [ite_eq_right contained, ite_eq_right (show ¬(0#8 ^^^ 1#8) = 0#8 by decide)]
      have no : ¬∃ h rest, T H = h :: rest ∧ rest.length < best.length ∧
          back S t (best.length - 1 - rest.length) = a ∧
          readLE S.start (a + 112#64) 1 &&& 12#64 = 0#64 ∧
          CheckpointAbove points best rest.length := by
        rintro ⟨h', rest', eq', inside, found, -⟩
        rw [eq] at eq'
        cases eq'
        exact contained ⟨inside, found⟩
      xgo_run
      xgo_return
      refine ⟨fun yes => absurd yes no, fun _ => ?_, ?_, ?_⟩
      · simp only []
      all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
