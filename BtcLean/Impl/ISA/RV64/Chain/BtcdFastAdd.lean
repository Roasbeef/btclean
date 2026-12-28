import BtcLean.Impl.ISA.BlockImages.BtcdFlagsRV64
import BtcLean.Impl.ISA.BlockRules.FastAdd
import BtcLean.Impl.ISA.RV64.Chain.BtcdIndexRead
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewRead
import BtcLean.Impl.ISA.RV64.Chain.Go.CheckpointsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Compare
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeAt

/-!
  # btcd's canFastAdd on RV64

  btcd does not check the scripts of a block that its best header chain has below a checkpoint.

  Checked claims:
  * `leads_btcdCanFastAdd`: the function returns one if the block has a fast add, and zero
    otherwise. It releases its locks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The block with the hash `H` has a fast add. The index has it with the chain `T H`. The best
header chain, a view with the tip `t`, has its node at its height, the status of the node is not
invalid, and a checkpoint at or above it names a block of that chain. -/
def FastAddable (S : Given) (f : List (BitVec 8) → Word) (T : Hash256 → List BlockHeader)
    (H : Hash256) (t : Word) (best : List BlockHeader) (points : List (Nat × Hash256)) : Prop :=
  ∃ h rest, T H = h :: rest ∧ rest.length < best.length ∧
    back S t (best.length - 1 - rest.length) = f (hashKey H) ∧
    statusOf S f H &&& 12#64 = 0#64 ∧ CheckpointAbove points best rest.length

variable {G : Program} {S : Given} {V : IndexView} {u q : Nat → Word} {heap start m : Memory}
  {t a b lock : Word} {best : List BlockHeader} {points : List (Nat × Hash256)}
  {claim : (Nat → Word) → Memory → Prop} {height i : Nat} {h : BlockHeader}

/-- The ranges that `canFastAdd` writes. The caller has the stack pointer `x`, the lock of the
index is at `lock` and the lock of the view at `v`. -/
abbrev fastWrites (x lock v : Word) : List (Word × Nat) :=
  [(x + 8#64, 16), (lock, 4), (v, 4)]

set_option maxRecDepth 65536 in
/-- The loop restores its registers from the stack and takes the next checkpoint. -/
private theorem leads_fastNext {post : State → Prop} {x len ptr : Word}
    (code : Linked G.p BtcdFlagsRV64.image heap)
    (frame : Owned G.p.readable G.p.writable 8 (x + 18446744073709551544#64, 72))
    (spill : Owned G.p.readable G.p.writable 8 (x + 8#64, 16))
    (top : q 2 = x + 18446744073709551544#64) (chain_ : readLE heap (x + 8#64) 8 = b)
    (at_i : readLE heap (x + 18446744073709551576#64) 8 = BitVec.ofNat 64 i)
    (at_len : readLE heap (x + 18446744073709551584#64) 8 = len)
    (at_node : readLE heap (x + 18446744073709551592#64) 8 = a)
    (at_ptr : readLE heap (x + 18446744073709551600#64) 8 = ptr)
    (next : ∀ v, v 5 = b → v 6 = ptr + 16#64 → v 7 = len → v 8 = a →
      v 9 = BitVec.ofNat 64 (i + 1) → Keeps [2, 27] v q →
      Leads G.p G.lib ⟨0x2ee1a4#64, v, heap⟩ post) :
    Leads G.p G.lib ⟨0x2ee1ea#64, q, heap⟩ post := by
  go_run 0x8c
  refine next _ ?_ ?_ ?_ ?_ ?_ (by rv_keeps)
  all_goals simp only [↓readPut, BitVec.ofNat_add]

set_option maxRecDepth 65536 in
/-- The loop looks for a checkpoint from the number `i` on. -/
private theorem leads_fastLoop {v : Word} (lib : BlockLibrary G)
    (at_view : readLE S.start (u 10 + 176#64) 8 = v)
    (view : ViewAt G S v t best)
    (checkpoints : CheckpointsAt G S (u 10) points) (node : NodeAt G S a h height)
    (field : Shown G.p.readable 8 (u 10 + 176#64, 8)) (field' : Within S.I (u 10 + 176#64, 8))
    (link : (u 1).toNat % 2 = 0) (thread : u 27 = G.thread)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551544#64, 72))
    (spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 16))
    (held : Owned G.p.readable G.p.writable 4 (v, 4))
    (away : Away (u 2 + 18446744073709551544#64, 72)
      (fastWrites (u 2) lock v))
    (apart : Away (lock, 4) [(v, 4)]) (apart' : Away (u 2 + 8#64, 16) [(lock, 4), (v, 4)])
    (code : Linked G.p BtcdFlagsRV64.image heap) (views : Linked G.p BtcdViewRV64.image heap)
    (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (now : Now G S ⟨u 2, fastWrites (u 2) lock v, 0, start⟩
      (u 2 + 18446744073709551544#64) (G.deep + 48)
      ((u 2 + 18446744073709551544#64, 72) :: fastWrites (u 2) lock v)
      ((u 2 + 18446744073709551544#64, 72) ::
        (fastWrites (u 2) lock v ++ [(u 11, 32)])) [] 0 heap)
    (free : readLE heap v 4 = 0#64)
    (free' : readLE heap lock 4 = 0#64)
    (link_ : readLE heap (u 2 + 18446744073709551544#64) 8 = u 1)
    (chain_ : readLE heap (u 2 + 8#64) 8 = u 10)
    (at_node : readLE heap (u 2 + 18446744073709551592#64) 8 = a)
    (at_len : readLE heap (u 2 + 18446744073709551584#64) 8 = BitVec.ofNat 64 points.length)
    (le : i ≤ points.length) (top : q 2 = u 2 + 18446744073709551544#64)
    (thread' : q 27 = G.thread) (at5 : q 5 = u 10)
    (at6 : q 6 = S.data (u 10) + BitVec.ofNat 64 (16 * i))
    (at7 : q 7 = BitVec.ofNat 64 points.length) (at8 : q 8 = a) (at9 : q 9 = BitVec.ofNat 64 i)
    (done : ∀ (x : Word) q heap, q 10 = x →
      (CheckpointAbove (points.drop i) best height → x = 1#64) →
      (¬CheckpointAbove (points.drop i) best height → x = 0#64) →
      readLE heap v 4 = 0#64 → readLE heap lock 4 = 0#64 → claim q heap) :
    Leads G.p G.lib ⟨0x2ee1a4#64, q, heap⟩
      (Returned G ⟨btcdRV64FlagsFastAddBase, u, start⟩
        (fastWrites (u 2) lock v) 0 claim) := by
  have still := now.world.still
  have skirts := now.skirts
  have few := checkpoints.few
  have own := node.own
  have shown := node.shown
  have height_ := node.height
  have low := node.low
  unfold fastWrites at now skirts away ⊢
  simp only [List.cons_append, List.nil_append] at now skirts
  obtain ⟨left, eq⟩ : ∃ left, left = points.length - i := ⟨_, rfl⟩
  induction left generalizing i q heap with
  | zero =>
    have all : points.length ≤ i := by omega
    have none : ¬CheckpointAbove (points.drop i) best height := by
      rw [List.drop_eq_nil_of_le all]
      rintro ⟨_, mem, -⟩
      cases mem
    go_run
    rw [toInt_small (by omega), toInt_small (by omega), ite_eq_left (by omega)]
    go_run
    go_return
    refine done 0#64 _ _ ?g₁ (fun yes => absurd yes none) (fun _ => rfl) ?g₂ ?g₃
    case g₁ => simp only [↓readPut]
    exacts [free, free']
  | succ left ih =>
    have lt : i < points.length := by omega
    have height_i := checkpoints.height i lt
    have low_i : points[i].1 < 2 ^ 31 := checkpoints.low _ (List.getElem_mem lt)
    have cell : Part (S.data (u 10) + BitVec.ofNat 64 (16 * i), 4)
        (S.data (u 10), 16 * points.length) :=
      Part.at_ (s := (S.data (u 10), 16 * points.length)) _ _
        (by rw [BitVec.toNat_ofNat]; dsimp only; omega)
    have inner := checkpoints.inner
    have cells := checkpoints.cells
    go_run
    rw [toInt_small (by omega), toInt_small (by omega), ite_eq_right (by omega)]
    go_run
    rw [height_signed low_i, height_signed (by omega : height < 2 ^ 31),
      toInt_small (by omega), toInt_small (by omega)]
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
      go_run 0x8c
      refine ih (i := i + 1) code views jumps now free free' link_ chain_ at_node at_len (by omega)
        ?top ?thread ?at5 ?at6 ?at7 ?at8 ?at9
        (fun x q heap at_ yes no => done x q heap at_ (fun c => yes (other.mp c))
          (fun c => no fun c' => c (other.mpr c'))) still (by omega)
      case top => simp only [↓readPut]
      case thread => simp only [↓readPut]
      case at5 => simp only [↓readPut]
      case at6 => simp only [↓readPut, Nat.mul_add, BitVec.ofNat_add, Nat.mul_one]
      case at7 => simp only [↓readPut]
      case at8 => simp only [↓readPut]
      case at9 => simp only [↓readPut, BitVec.ofNat_add]
    · go_run
      go_call leads_viewNode (height := points[i].1) (t := t) (l := best) views with
        q₂ heap₂ ⟨at10, free₂⟩
      · simp only [readMemory]
      have next : ∀ (w : Nat → Word) (last : Memory), Linked G.p BtcdFlagsRV64.image last →
          Linked G.p BtcdViewRV64.image last → Linked G.p BtcdJumpsRV64.image last →
          Now G S ⟨u 2, fastWrites (u 2) lock v, 0, start⟩ (u 2 + 18446744073709551544#64)
            (G.deep + 48) ((u 2 + 18446744073709551544#64, 72) :: fastWrites (u 2) lock v)
            ((u 2 + 18446744073709551544#64, 72) :: (fastWrites (u 2) lock v ++ [(u 11, 32)]))
            [] 0 last →
          Still S.I S.start last → readLE last v 4 = 0#64 → readLE last lock 4 = 0#64 →
          readLE last (u 2 + 18446744073709551544#64) 8 = u 1 →
          readLE last (u 2 + 8#64) 8 = u 10 →
          readLE last (u 2 + 18446744073709551576#64) 8 = BitVec.ofNat 64 i →
          readLE last (u 2 + 18446744073709551584#64) 8 = BitVec.ofNat 64 points.length →
          readLE last (u 2 + 18446744073709551592#64) 8 = a →
          readLE last (u 2 + 18446744073709551600#64) 8 =
            S.data (u 10) + BitVec.ofNat 64 (16 * i) →
          w 2 = u 2 + 18446744073709551544#64 → w 27 = G.thread →
          (CheckpointAbove (points.drop i) best height ↔
            CheckpointAbove (points.drop (i + 1)) best height) →
          Leads G.p G.lib ⟨0x2ee1ea#64, w, last⟩
            (Returned G ⟨btcdRV64FlagsFastAddBase, u, start⟩ (fastWrites (u 2) lock v) 0
              claim) := by
        intro w last code views jumps now still free free' link_ chain_ at_i at_len at_node at_ptr
          top thread other
        refine leads_fastNext code frame spill top chain_ at_i at_len at_node at_ptr
          fun w' at5 at6 at7 at8 at9 keep => ?_
        refine ih (q := w') (heap := last) (i := i + 1) code views jumps now free free' link_
          chain_ at_node at_len (by omega) ((keep 2 (by simp)).trans top)
          ((keep 27 (by simp)).trans thread) at5 ?at6 at7 at8 at9
          (fun x q heap at_ yes no => done x q heap at_ (fun c => yes (other.mp c))
            (fun c => no fun c' => c (other.mpr c'))) still (by omega)
        rw [at6, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      by_cases inside : points[i].1 < best.length
      · rw [ite_eq_left inside] at at10
        have k_lt : best.length - 1 - points[i].1 < best.length := by omega
        have chain := view.chain.drop (Nat.le_of_lt k_lt)
        rw [List.drop_eq_getElem_cons k_lt] at chain
        have found := chain.1
        have ptr_some : readLE S.start
            (S.data (u 10) + (BitVec.ofNat 64 (16 * i) + 8#64)) 8 ≠ 0#64 := by
          rw [← BitVec.ofNat_add]
          exact checkpoints.some i lt
        go_run
        rw [ite_eq_right found.some]
        go_run
        rw [ite_eq_right ptr_some]
        go_run
        go_call lib.texts (best[best.length - 1 - points[i].1]'k_lt).hash.bytes
          points[i].2.bytes with q₃ heap₃ eq
        · rw [(best[best.length - 1 - points[i].1]'k_lt).hash.property]
        · rw [(best[best.length - 1 - points[i].1]'k_lt).hash.property]
          omega
        · exact found.hash
        · rw [← BitVec.ofNat_add]
          exact checkpoints.hash i lt
        · rw [points[i].2.property, (best[best.length - 1 - points[i].1]'k_lt).hash.property]
        have found_at : best.reverse[points[i].1]? =
            some (best[best.length - 1 - points[i].1]'k_lt) := by
          rw [List.getElem?_reverse inside, List.getElem?_eq_getElem k_lt]
        by_cases same : (best[best.length - 1 - points[i].1]'k_lt).hash.bytes = points[i].2.bytes
        · rw [ite_eq_left same] at eq
          have yes : CheckpointAbove (points.drop i) best height :=
            step.mpr (.inl ⟨by omega, _, found_at, Subtype.ext same⟩)
          go_run
          go_return
          refine done 1#64 _ _ ?m₁ (fun _ => rfl) (fun no => absurd yes no) ?m₂ ?m₃
          case m₁ => simp only [↓readPut]
          all_goals simp only [readMemory]
        · rw [ite_eq_right same] at eq
          have other : CheckpointAbove (points.drop i) best height ↔
              CheckpointAbove (points.drop (i + 1)) best height := by
            rw [step]
            refine or_iff_right fun ⟨_, hd, at_hd, hashes⟩ => ?_
            rw [found_at] at at_hd
            cases at_hd
            exact same (congrArg (·.val) hashes)
          go_run 0xd2
          refine next _ _ code views jumps now still ?h₁ ?h₂ ?h₃ ?h₄ ?h₅ ?h₆ ?h₇ ?h₈ ?h₉ ?h₁₀
            other
          case h₉ => simp only [↓readPut, *]
          case h₁₀ => simp only [↓readPut, *]
          all_goals first | rfl | simp only [readMemory]
      · rw [ite_eq_right inside] at at10
        have other : CheckpointAbove (points.drop i) best height ↔
            CheckpointAbove (points.drop (i + 1)) best height := by
          rw [step]
          refine or_iff_right fun ⟨_, hd, eq, _⟩ => ?_
          rw [List.getElem?_eq_none (by simpa using inside)] at eq
          cases eq
        go_run 0xd2
        refine next _ _ code views jumps now still free₂ ?f₁ ?f₂ ?f₃ ?f₄ ?f₅ ?f₆ ?f₇ ?f₈ ?f₉
          other
        case f₈ => simp only [*]
        case f₉ => simp only [*]
        all_goals first | rfl | simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The function says whether the block with the hash `H` has a fast add. -/
theorem leads_btcdCanFastAdd {r : Nat → Word} {f : List (BitVec 8) → Word} {n : Nat}
    {T : Hash256 → List BlockHeader} {H : Hash256}
    (lib : IndexLibrary G V) (bytes : BlockLibrary G)
    (code : Linked G.p BtcdFlagsRV64.image m) (indexes : Linked G.p BtcdIndexRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (field : Shown G.p.readable 8 (r 10 + 160#64, 8)) (field' : Within S.I (r 10 + 160#64, 8))
    (head : Shown G.p.readable 8 (r 10 + 176#64, 8)) (head' : Within S.I (r 10 + 176#64, 8))
    (index : IndexAt G V S (S.data (r 10 + 160#64)) f n) (tree : TreeAt G S f T)
    (view : ViewAt G S (S.data (r 10 + 176#64)) t best)
    (checkpoints : CheckpointsAt G S (r 10) points)
    (ready : Ready G S r m
      (fastWrites (r 2) (S.data (r 10 + 160#64) + 40#64) (S.data (r 10 + 176#64))) [(r 11, 32)]
      (G.deep + 48 + 72) 0)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (lock : Owned G.p.readable G.p.writable 4 (S.data (r 10 + 160#64) + 40#64, 4))
    (lock' : Owned G.p.readable G.p.writable 4 (S.data (r 10 + 176#64), 4))
    (free : readLE m (S.data (r 10 + 160#64) + 40#64) 4 = 0#64)
    (free' : readLE m (S.data (r 10 + 176#64)) 4 = 0#64)
    (key : Shown G.p.readable 1 (r 11, 32)) (at_ : Symbolic.Bytes m (r 11) H.bytes) :
    Leads G.p G.lib ⟨btcdRV64FlagsFastAddBase, r, m⟩
      (Returned G ⟨btcdRV64FlagsFastAddBase, r, m⟩
        (fastWrites (r 2) (S.data (r 10 + 160#64) + 40#64) (S.data (r 10 + 176#64))) 0
        fun q heap => (FastAddable S f T H t best points → q 10 = 1#64) ∧
          (¬FastAddable S f T H t best points → q 10 = 0#64) ∧
          readLE heap (S.data (r 10 + 160#64) + 40#64) 4 = 0#64 ∧
          readLE heap (S.data (r 10 + 176#64)) 4 = 0#64) := by
  have own₁ := checkpoints.own
  have shown₁ := checkpoints.shown
  have size := checkpoints.size
  unfold fastWrites at ready ⊢
  have apart : Away (S.data (r 10 + 160#64) + 40#64, 4) [(S.data (r 10 + 176#64), 4)] :=
    fun s mem => ready.separate.2.1 s (List.mem_append_left _ mem)
  have apart' : Away (r 2 + 8#64, 16)
      [(S.data (r 10 + 160#64) + 40#64, 4), (S.data (r 10 + 176#64), 4)] :=
    fun s mem => ready.separate.1 s (List.mem_append_left _ mem)
  go_start 72
  go_run
  go_call leads_indexLookup (n := n) (f := f) lib indexes with q heap ⟨node, free₁⟩
  · simp only [readMemory]
  generalize key_ : keyAt _ (r 11) 32 = k at node
  have keys : k = hashKey H := key_ ▸ (key_same (by region)).trans (hashKey_at at_)
  rw [keys] at node
  clear key_ keys
  have chain := tree.chain H
  have status := tree.status H
  have chainT : T H = T H := rfl
  unfold FastAddable statusOf
  generalize f (hashKey H) = a at node chain status ⊢
  go_run
  refine leads_branch (fun isNil => ?_) fun isNode => ?_
  · have nil := chain.nil_iff.mp isNil
    have no : ¬∃ h rest, T H = h :: rest ∧ rest.length < best.length ∧
        back S t (best.length - 1 - rest.length) = a ∧
        readLE S.start (a + 112#64) 1 &&& 12#64 = 0#64 ∧
        CheckpointAbove points best rest.length := by
      rintro ⟨h, rest, eq, -⟩
      rw [nil] at eq
      cases eq
    go_run
    go_return
    refine ⟨fun yes => absurd yes no, fun _ => ?_, ?_, ?_⟩
    · simp only []
    all_goals simp only [readMemory]
  · have known := chain.nil_iff.not.mp isNode
    obtain ⟨head₁, rest, eq⟩ := List.exists_cons_of_ne_nil known
    rw [eq] at chain
    go_run
    go_call leads_viewContains (head := head₁) (rest := rest) (t := t) (l := best) views with
      q₂ heap₂ ⟨has, free₂⟩
    · simp only [readMemory]
    by_cases contained : rest.length < best.length ∧
        back S t (best.length - 1 - rest.length) = a
    · rw [ite_eq_left contained] at has
      go_run
      have top_node := chain.1
      have bits : Shown G.p.readable 1 (a + 112#64, 1) :=
        ⟨Nat.mod_one _, top_node.shown.read.field 112 1 (by omega)⟩
      go_call leads_indexStatus indexes with q₃ heap₃ ⟨state, free₃⟩
      · simp only [readMemory]
      · exact index.shown
      · exact status (by rw [eq]; simp)
      go_run
      refine leads_branch (fun good => ?_) fun bad => ?_
      · go_run 0x8c
        refine leads_fastLoop (lib := bytes) (i := 0) (u := r) (start := m) (a := a) (h := head₁)
          (height := rest.length) rfl view checkpoints chain.1 head head' link thread ?z₁ spill
          lock' ?z₂ apart apart' code views jumps (now.stores (by region)) ?z₃ ?z₄ ?z₅ ?z₆
          ?z₇ ?z₈ (Nat.zero_le _)
          ?y₁ ?y₂ ?y₃ ?y₄ ?y₅ ?y₆ ?y₇ ?done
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
        case z₁ => exact frame
        case z₂ => exact fun s mem => away s (List.mem_append_left [(r 11, 32)] mem)
        case y₄ =>
          simp only [↓readPut]
          exact (BitVec.add_zero _).symm
        all_goals simp only [readMemory, ↓readPut, *]
      · have no : ¬∃ h rest, T H = h :: rest ∧ rest.length < best.length ∧
            back S t (best.length - 1 - rest.length) = a ∧
            readLE S.start (a + 112#64) 1 &&& 12#64 = 0#64 ∧
            CheckpointAbove points best rest.length := by
          rintro ⟨_, _, -, -, -, fine, -⟩
          exact bad fine
        go_run
        go_return
        refine ⟨fun yes => absurd yes no, fun _ => ?_, ?_, ?_⟩
        · simp only []
        · exact free₃
        · change readLE heap₃ (readLE S.start (r 10 + 176#64) 8) 4 = 0#64
          simp only [readMemory]
    · rw [ite_eq_right contained] at has
      have no : ¬∃ h rest, T H = h :: rest ∧ rest.length < best.length ∧
          back S t (best.length - 1 - rest.length) = a ∧
          readLE S.start (a + 112#64) 1 &&& 12#64 = 0#64 ∧
          CheckpointAbove points best rest.length := by
        rintro ⟨h', rest', eq', inside, found, -⟩
        rw [eq] at eq'
        cases eq'
        exact contained ⟨inside, found⟩
      go_run
      go_return
      refine ⟨fun yes => absurd yes no, fun _ => ?_, ?_, ?_⟩
      · simp only []
      · simp only [readMemory]
      · exact free₂

end BtcLean.Impl.ISA.RV64.Chain
