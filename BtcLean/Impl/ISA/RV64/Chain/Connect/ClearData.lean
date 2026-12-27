import BtcLean.Impl.ISA.RV64.Chain.Connect.ClearObject
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyData

/-!
# The loop that clears the script check data

Checked claims:

* `clearStart`: the function stores the ends of the vector.
* `clearOne`: it clears one object and goes on with the next one, if there is one.
* `clearRest`: it clears the objects one after the other, by induction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c D : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' G : List (Word × Nat)} {spent count i : Nat} {m heap : Memory}

/-- The end of the vector. -/
abbrev dataEnd (D : Word) (count : Nat) : Word := D + BitVec.ofNat 64 (296 * count)

/-- The words of the frame with the ends of the vector. -/
def dataWords (C : ConnectContext) (c D : Word) (count : Nat) : List (Word × Word) :=
  (2952#64, D) :: (2944#64, dataEnd D count) :: (2200#64, D) :: (2184#64, dataEnd D count) ::
    startWords C c

/-- The words lie in the frame. -/
theorem dataWords_part {C : ConnectContext} :
    ∀ w ∈ dataWords C c D count, Part (r 2 - w.1, 8) (connectStack r) := by
  unfold dataWords startWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region,
    by region, by region, by region, by region⟩

/-- A range for called functions is not one of them. -/
theorem dataWords_calls {C : ConnectContext} {q : Word × Nat}
    (part : Part q (r 2 - 1051696#64, 1048576)) :
    ∀ w ∈ dataWords C c D count, Apart q (r 2 - w.1, 8) := by
  refine fun w mem => Apart.mono ?_ part
  revert w
  unfold dataWords startWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region,
    by region, by region, by region, by region⟩

/-- Nor is a range among the local objects after the script check data. -/
theorem dataWords_gap {C : ConnectContext} {q : Word × Nat} (part : Part q (r 2 - 2176#64, 2056)) :
    ∀ w ∈ dataWords C c D count, Apart q (r 2 - w.1, 8) := by
  refine fun w mem => Apart.mono ?_ part
  revert w
  unfold dataWords startWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region,
    by region, by region, by region, by region⟩

/-- Nor is a range in the slot for the end of the script check data. -/
theorem dataWords_edge {C : ConnectContext} {q : Word × Nat} (part : Part q (r 2 - 2192#64, 8)) :
    ∀ w ∈ dataWords C c D count, Apart q (r 2 - w.1, 8) := by
  refine fun w mem => Apart.mono ?_ part
  revert w
  unfold dataWords startWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region,
    by region, by region, by region, by region⟩

/-- The function has a block for `count` objects at `D`. -/
def DataBlock (p : Permissions) (H : Heap (Data p)) (D : Word) (count : Nat) (heap : Memory) :
    Prop :=
  (D ≠ 0#64 ∧ H.block heap D (296 * count)) ∧ Owned p.readable p.writable 16 (D, 296 * count)

/-- It keeps the block in steps that return no block. -/
theorem DataBlock.since {T : List (Word × Nat)} {k : Nat} {out : Memory}
    (h : DataBlock p H D count heap) (some : 0 < count) (step : Since H [] T k heap out) :
    DataBlock p H D count out :=
  ⟨⟨h.1.1, step.blocks _ _ (by omega) h.1.1 h.1.2 (by simp)⟩, h.2⟩

/-- The function has cleared `i` objects. -/
def ClearAt (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (o : Word) (spent : Nat) (D : Word) (i : Nat) : State → Prop :=
  FrameAt site lib cell o spent [(D, 296 * b.txs.val.length)]
    (dataWords (mainContext s b) c D b.txs.val.length) fun q heap =>
      (q 8 = D + BitVec.ofNat 64 (296 * i) ∧ q 18 = dataEnd D b.txs.val.length) ∧
        DataBlock p H D b.txs.val.length heap ∧ Zeros heap D (296 * i)

set_option maxRecDepth 65536 in
/-- The function stores the ends of the vector. -/
theorem clearStart (site : ConnectSite B K r pow s b e rest n c t F m) (regs : EarlyRegs r u)
    (idle : u 21 = u 22) (words : Slots r (startWords (mainContext s b) c) heap)
    (u8 : u 8 = BitVec.ofNat 64 (296 * b.txs.val.length)) (u10 : u 10 = D)
    (block : DataBlock p H D b.txs.val.length heap) (some : 0 < b.txs.val.length)
    (now : EarlyOpen site lib cell none spent F' [(D, 296 * b.txs.val.length)] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1440#64, u, heap⟩
      (ClearAt site lib cell 1472#64 spent D 0) := by
  have stack := site.stack
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectFrames_loaded (now.state.saved.code .connectBlock)
  rv_run code' 156
  refine leads_pause (known := fun mid => Changes [(r 2 - 2952#64, 16), (r 2 - 2200#64, 8),
      (r 2 - 2184#64, 8)] heap mid ∧ readLE mid (r 2 - 2952#64) 8 = D ∧
        readLE mid (r 2 - 2944#64) 8 = dataEnd D b.txs.val.length ∧
          readLE mid (r 2 - 2200#64) 8 = D ∧
            readLE mid (r 2 - 2184#64) 8 = dataEnd D b.txs.val.length)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, one, two, three, four⟩
  refine name_regs fun w regs' => ?_
  have w8 : w 8 = D := by subst regs'; rv_fact
  have w18 : w 18 = dataEnd D b.txs.val.length := by subst regs'; rv_fact
  replace idle : w 21 = w 22 := by subst regs'; exact idle
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u8 u10
    rv_keeps)
  clear regs' u2 u8 u10
  have parts : ∀ q ∈ [(r 2 - 2952#64, 16), (r 2 - 2200#64, 8), (r 2 - 2184#64, 8)],
      Early r [(D, 296 * b.txs.val.length)] q := by
    rv_each ⟨early_locals (by region), early_locals (by region), early_locals (by region)⟩
  replace block := block.since some (now.since stores parts)
  obtain ⟨now, words⟩ := now.stored words stores (changes_frozen stores (by
    rv_each ⟨by region, by region, by region⟩)) parts startWords_part (by
      rv_each ⟨.inl (startWords_slots (by region)), .inl (startWords_apart (by region)),
        .inl (startWords_apart (by region))⟩)
  refine .done ⟨rfl, ⟨regs, idle⟩, ?_, ⟨⟨?_, w18⟩, block, fun i lt => by omega⟩, F', now⟩
  · unfold dataWords Slots
    simp only [List.forall_mem_cons]
    exact ⟨one, two, three, four, words⟩
  · rw [Nat.mul_zero, BitVec.add_zero]
    exact w8

/-- The object `i` in the block. -/
theorem data_object (block : DataBlock p H D count heap) (lt : i < count) :
    Owned p.readable p.writable 8 (D + BitVec.ofNat 64 (296 * i), 296) ∧
      Part (D + BitVec.ofNat 64 (296 * i), 296) (D, 296 * count) := by
  have own := block.2
  have fits : 296 * i + 296 ≤ 296 * count := by omega
  refine ⟨⟨⟨?_, own.read.field (296 * i) 296 fits⟩, own.write.field (296 * i) 296 fits⟩,
    part_slice fits⟩
  have := own.aligned
  dsimp only at this ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The end is the address of the next object if and only if there is no further one. -/
theorem data_ends (many : 296 * count ≤ largeLimit) (lt : i < count) :
    dataEnd D count = D + BitVec.ofNat 64 (296 * (i + 1)) ↔ i + 1 = count := by
  unfold largeLimit at many
  constructor
  · intro same
    have := congrArg BitVec.toNat ((BitVec.add_right_inj D).mp same)
    rw [toNat_small (a := 296 * count) (by omega),
      toNat_small (a := 296 * (i + 1)) (by omega)] at this
    omega
  · intro last
    rw [dataEnd, last]

/-- The address of the next object. -/
theorem data_next : D + BitVec.ofNat 64 (296 * i) + 296#64 =
    D + BitVec.ofNat 64 (296 * (i + 1)) := by
  rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

set_option maxRecDepth 65536 in
/-- The function clears the object `i`. -/
theorem clearOne (site : ConnectSite B K r pow s b e rest n c t F m) (lt : i < b.txs.val.length)
    (many : 296 * b.txs.val.length ≤ largeLimit)
    (now : ClearAt site lib cell 1472#64 spent D i ⟨coreRV64ConnectBlockBase + 1472#64, u, heap⟩) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1472#64, u, heap⟩ fun out =>
      ClearAt site lib cell (if i + 1 = b.txs.val.length then 1650#64 else 1472#64) spent D
        (i + 1) out := by
  obtain ⟨-, ⟨regs, idle⟩, words, ⟨⟨u8, u18⟩, block, zeros⟩, F', now⟩ := now
  dsimp only at regs idle words u8 u18 block zeros now
  have stack := site.stack
  obtain ⟨own, part⟩ := data_object block lt
  have gap := now.state.over.away _ (.head _) _ (List.mem_append_right _ (.head _))
  have parts : ∀ q ∈ [(D + BitVec.ofNat 64 (296 * i), 296), (r 2 - 7216#64, 4096)],
      Early r [(D, 296 * b.txs.val.length)] q := by
    rv_each ⟨.inr ⟨_, .head _, part⟩, early_calls (by region)⟩
  refine (clearObject now.state.saved.host now.state.saved.code (by region) own
    ((gap.mono part).mono_right (by region)).symm regs.u2 u8).bind ?_
  rintro ⟨pc, w, mid⟩ ⟨rfl, ⟨⟨kept, w8⟩, stores, still⟩, zeros'⟩
  dsimp only at kept w8 stores still zeros'
  replace block := block.since (by omega) (now.since stores parts)
  obtain ⟨now, words⟩ := now.stored words stores still parts dataWords_part (by
    rv_each ⟨.inr ⟨_, .head _, part⟩, .inl (dataWords_calls (by region))⟩)
  have w18 := (kept 18 (by decide)).trans u18
  replace idle : w 21 = w 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  replace regs : EarlyRegs r w := regs.after fun k mem => kept k (by revert k; decide)
  replace zeros : Zeros mid D (296 * (i + 1)) := by
    have low : Copy heap mid D D (296 * i) := changes_copy stores (by
      rv_each ⟨by
          have := slice_apart (a := D) (o := 0) (k := 296 * i) (q := 296 * i) (j := 296)
            (by omega) (by unfold largeLimit at many; omega)
          rwa [show D + BitVec.ofNat 64 0 = D from BitVec.add_zero D] at this,
        (gap.symm.mono (by region)).mono_right fun x hit => by
          have : (x - D).toNat < 296 * i := hit
          change (x - D).toNat < 296 * b.txs.val.length
          omega⟩)
    intro j lt'
    by_cases before : j < 296 * i
    · exact (low j before).trans (zeros j before)
    · have := zeros' (j - 296 * i) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
  clear kept u8 u18 stores still zeros' gap parts own part
  have code' := connectFrames_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  rw [data_next] at w8
  rw [← BitVec.add_assoc, data_next, if_congr (data_ends many lt) rfl rfl]
  refine .done ⟨?_, ⟨regs, idle⟩, words, ⟨⟨w8, w18⟩, block, zeros⟩, F', now⟩
  dsimp only
  split <;> rfl

/-- The function clears the objects from `i` on. -/
theorem clearRest (site : ConnectSite B K r pow s b e rest n c t F m) (lt : i < b.txs.val.length)
    (many : 296 * b.txs.val.length ≤ largeLimit)
    (now : ClearAt site lib cell 1472#64 spent D i ⟨coreRV64ConnectBlockBase + 1472#64, u, heap⟩) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1472#64, u, heap⟩
      (ClearAt site lib cell 1650#64 spent D b.txs.val.length) := by
  induction left : b.txs.val.length - i generalizing i u heap with
  | zero => omega
  | succ k ih =>
    refine (clearOne site lt many now).bind ?_
    rintro ⟨pc, w, mid⟩ now
    by_cases last : i + 1 = b.txs.val.length
    · rw [ite_eq_left last, last] at now
      exact .done now
    · rw [ite_eq_right last] at now
      obtain rfl : pc = _ := now.1
      exact ih (by omega) now (by omega)

end BtcLean.Impl.ISA.RV64.Chain
