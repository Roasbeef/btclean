import BtcLean.Impl.ISA.RV64.Chain.HoldGrant

/-!
  # The start of a function that owns the best chain

  The function maybeAcceptBlock gets the BlockChain from its caller. It owns the view of the
  best chain, the block index and the coins while it runs. It gets further storage that it only
  reads at first.

  Checked claims:
  * `Ready.hold`: the state of such a function behind the allocation of its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The fixed values of a function that starts with the memory `m`. It writes the ranges `f` of
its caller. The ranges `ks` are the further storage, and those of `old` are the storage of the
best chain. New storage may take the ranges `gs`. -/
abbrev holdOpen (u : Nat → Word) (m : Memory) (cost : Nat) (b i v sp : Word)
    (f gs ks old : List (Word × Nat)) : HoldSite where
  entry := ⟨u 2, holdRanges i v f ++ (ks ++ old), cost, m⟩
  old := gs ++ (ks ++ old)
  kept := ks
  base := m
  b := b
  i := i
  v := v
  sp := sp

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given}
  {f gs ks : List (Word × Nat)} {s : BestStore} {t b i v sp : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth d n cost : Nat} {u : Nat → Word} {m : Memory}

/-- The state behind the allocation of the frame. -/
theorem Ready.hold (ready : Ready G S u m (holdRanges i v f) (ks ++ s.ranges) depth cost)
    (able : ∀ r ∈ ks ++ s.ranges, Able G S r) (split : d + n ≤ depth) (even : n % 8 = 0)
    (at_ : sp = u 2 - BitVec.ofNat 64 n) (site : BestSite G S b i v) (off : Off G (v, 32))
    (far : ∀ r ∈ ks, Away r s.ranges) (offs : ∀ r ∈ ks, Off G r)
    (index : BestIndex G V S m i v s t l W) (held : C.holds S m b s.coins c) :
    HoldRun G V C S (holdOpen u m cost b i v sp f gs ks s.ranges) ((sp, n) :: f) [] s t l W c d cost
      (Btcd.RiscV.put u 2 sp) m ∧
    Grants G S (holdOpen u m cost b i v sp f gs ks s.ranges) ks := by
  have now := (ready.enter split even at_).widen (hs := ks ++ s.ranges)
  have pool : Pool G S ⟨u 2, holdRanges i v f ++ (ks ++ s.ranges), cost, m⟩ sp
      ((sp, n) :: (holdRanges i v f ++ [])) (ks ++ s.ranges) m :=
    Ready.pool (l := []) ready able (fun _ _ _ mem => nomatch mem) (by omega) at_
  have near {r : Word × Nat} (mem : r ∈ holdRanges i v ((sp, n) :: f)) :
      r = (sp, n) ∨ r ∈ holdRanges i v f := by
    rcases mem_ranges.mp mem with mem | mem
    · exact .inr (mem_ranges.mpr (.inl mem))
    · exact (List.mem_cons.mp mem).imp_right fun mem => mem_ranges.mpr (.inr mem)
  have away (r : Word × Nat) (mem : r ∈ ks ++ s.ranges) :
      Away r (holdRanges i v ((sp, n) :: f)) := fun w at_ => by
    refine pool.away r mem w ?_
    rw [List.append_nil]
    exact List.mem_cons.mpr (near at_)
  have frame := ready.frame (n := n) (by omega)
  rw [← at_] at frame
  have pairs : (holdRanges i v f).Pairwise Apart := by
    have := ready.separate
    generalize holdRanges i v f = xs at this
    clear * - this
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (fun t mem => this.1 t (List.mem_append_left _ mem)) (ih this.2)
  have apart : (holdRanges i v ((sp, n) :: f)).Pairwise Apart := by
    have p₁ := List.pairwise_cons.mp pairs
    have p₂ := List.pairwise_cons.mp p₁.2
    have p₃ := List.pairwise_cons.mp p₂.2
    have first {r : Word × Nat} (mem : r ∈ holdRanges i v f) : Apart (sp, n) r :=
      frame r (List.mem_append_left _ mem)
    refine List.pairwise_cons.mpr ⟨fun r mem => ?_, List.pairwise_cons.mpr ⟨fun r mem => ?_,
      List.pairwise_cons.mpr ⟨fun r mem => ?_, List.pairwise_cons.mpr ⟨fun r mem => first
        (.tail _ (.tail _ (.tail _ mem))), p₃.2⟩⟩⟩⟩
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | rfl | mem
      · exact p₁.1 _ (.head _)
      · exact p₁.1 _ (.tail _ (.head _))
      · exact (first (.head _)).symm
      · exact p₁.1 r (.tail _ (.tail _ mem))
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · exact p₂.1 _ (.head _)
      · exact (first (.tail _ (.head _))).symm
      · exact p₂.1 r (.tail _ mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact (first (.tail _ (.tail _ (.head _)))).symm
      · exact p₃.1 r mem
  have sub : Covered (holdRanges i v ((sp, n) :: f)) ((sp, n) :: holdRanges i v f) := fun r mem =>
    ⟨r, List.mem_cons.mpr (near mem), .refl⟩
  refine ⟨⟨⟨now.less sub (fun r mem => ?_) (fun r mem => ⟨r, mem, .refl⟩) le_rfl le_rfl, ?_,
    fun r mem x hit => ?_, site, off, apart, fun r mem => away r (List.mem_append_left _ mem),
      fun _ _ _ _ => rfl, rfl, ready.thread, index⟩, held⟩, fun r mem => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · refine ⟨r, ?_, .refl⟩
      exact (near mem).elim (· ▸ .head _) fun mem => .tail _ (List.mem_append_left _ mem)
    · exact ⟨r, .tail _ (List.mem_append_right _ (List.mem_append_left _ mem)), .refl⟩
  · have := pool.sub (ks := s.ranges) fun r mem => List.mem_append_right _ mem
    exact { this with
      away := fun r mem w at_ => (List.mem_append.mp at_).elim
        (away r (List.mem_append_right _ mem) w) fun at_ => (far w at_ r mem).symm }
  · have one := pool.held r (List.mem_append_right _ mem) x hit
    have two := pool.able r (List.mem_append_right _ mem) x hit
    exact ⟨two.1, two.2.1, one.live, fun _ => ⟨r, List.mem_append_right _
      (List.mem_append_right _ mem), hit⟩⟩
  · exact ⟨mem, able r (List.mem_append_left _ mem), offs r mem,
      pool.mine r (List.mem_append_left _ mem)⟩

end BtcLean.Impl.ISA.RV64.Chain
