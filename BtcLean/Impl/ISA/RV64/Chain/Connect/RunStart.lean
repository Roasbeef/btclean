import BtcLean.Impl.ISA.RV64.Chain.Connect.RoundState
import BtcLean.Impl.ISA.RV64.Chain.Connect.UndoRoom
import BtcLean.Impl.ISA.RV64.Chain.Connect.WideCaches

/-!
# The first state of the loop in `ConnectBlock`

Checked claims:

* `EarlyOpen.memory`: the memory of the loop for its first transaction.
* `runStart`: the function stores the numbers and the addresses for the loop, and it enters the
  loop.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c D U v : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' G T : List (Word × Nat)} {x : Option Hash256} {spent count total k : Nat}
  {m mid heap : Memory} {site : ConnectSite B K r pow s b e rest n c t F m}

/-- The memory of the function before the first transaction. -/
abbrev startOwn (D U : Word) (count : Nat) : RunOwn := ⟨U, D, count, 0#64, 0, [], []⟩

/-- The program may write the empty range at the null pointer. -/
theorem empty_own : Owned p.readable p.writable 8 (0#64, 0) :=
  ⟨⟨rfl, by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩, by decide,
    fun i lt => absurd lt (Nat.not_lt_zero i)⟩

/-- The memory of the loop for its first transaction. -/
theorem EarlyOpen.memory (now : EarlyOpen site lib cell x spent F'
      (frameBlocks D U b.txs.val.length) heap)
    (words : Slots r (undoWords (mainContext s b) c D b.txs.val.length U) heap)
    (held : UndoHeld p H D U b.txs.val.length heap) (some : 0 < b.txs.val.length) :
    RunMemory V r (K.ranges ++ connectOutside r n) F m s.utxos spent F'
      (startOwn D U b.txs.val.length) 0 heap := by
  obtain ⟨ready, gap, own, live, null⟩ := held
  have stack := site.stack
  have wide := now.build (new := [(0#64, 0)]) .refl .refl (T := []) (by simp) (by
    rintro g mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨fun x hit => absurd hit (Nat.not_lt_zero _), fun i lt => absurd lt (Nat.not_lt_zero i)⟩)
  have members : ∀ g, g ∈ (startOwn D U b.txs.val.length).ranges ↔
      g ∈ frameBlocks D U b.txs.val.length ++ [(0#64, 0)] := by
    intro g
    simp [RunOwn.ranges, RunOwn.others, undoOwn]
    tauto
  have none {q : Word × Nat} : Apart ((0#64 : Word), 0) q := fun x hit =>
    absurd hit (Nat.not_lt_zero _)
  have slot {w : Word} (h : readLE heap (r 2 - 2168#64) 8 = w) :
      readLE heap (r 2 - 2176#64 + 8#64) 8 = w := by rv_fact
  have slot' {w : Word} (h : readLE heap (r 2 - 2160#64) 8 = w) :
      readLE heap (r 2 - 2176#64 + 16#64) 8 = w := by rv_fact
  unfold undoWords frameWords Slots at words
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at words
  obtain ⟨u₁, u₂, u₃, -, h₁, h₂, h₃, -⟩ := words
  refine {
    over := wide.state.over.same_ranges members
    mine := fun g mem => wide.state.mine g ((members g).mp mem)
    gaps := ?_
    some := some
    undoOwn := own
    undoLive := live
    undoNone := null
    undoFirst := u₁
    undoLast := ?_
    undoEdge := u₃
    undoFit := Nat.zero_le _
    undo := fun j lt => absurd lt (Nat.not_lt_zero j)
    dataOwn := ?_
    dataLive := ready.1.1
    dataFit := Nat.zero_le _
    data := fun j lt => absurd lt (Nat.not_lt_zero j)
    fresh := ?_
    heights := ?_ }
  · simp only [RunOwn.ranges, RunOwn.others, undoOwn, List.flatMap_nil, List.flatten_nil,
      List.append_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨none, none⟩, gap.symm⟩
  · rw [List.length_nil, Nat.mul_zero, BitVec.add_zero]
    exact u₂
  · obtain ⟨⟨aligned, read⟩, write⟩ := ready.1.2
    exact ⟨⟨by dsimp only at aligned ⊢; omega, read⟩, write⟩
  · rw [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    exact ready.2
  · have part : Part (r 2 - 2176#64, 24) (r 2 - 1051696#64, 1051696) := by region
    exact ⟨by region, taken_part (now.state.over.mine _ (.head _)) part, h₁,
      by rw [Nat.mul_zero, BitVec.add_zero]; exact slot h₂,
      by rw [Nat.mul_zero, BitVec.add_zero]; exact slot' h₃, Nat.le_refl _, Nat.zero_le _,
      empty_own, .inl ⟨rfl, rfl⟩, none.symm⟩

/-- The slots for the numbers and the addresses of the loop. -/
abbrev startSlots (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 2992#64, 32), (r 2 - 3104#64, 8), (r 2 - 3072#64, 8)]

/-- The words that the function has stored lie in the frame. -/
theorem undoWords_part {C : ConnectContext} :
    ∀ w ∈ undoWords C c D count U, Part (r 2 - w.1, 8) (connectStack r) := by
  unfold undoWords
  simp only [List.forall_mem_cons]
  exact ⟨by region, by region, by region, frameWords_part⟩

/-- They are not in the slots for the loop. -/
theorem undoWords_slots {C : ConnectContext} :
    ∀ q ∈ startSlots r, ∀ w ∈ undoWords C c D count U, Apart q (r 2 - w.1, 8) := by
  unfold undoWords frameWords
  rv_each ⟨by (repeat' refine And.intro (by region) ?_); region,
    by (repeat' refine And.intro (by region) ?_); region,
    by (repeat' refine And.intro (by region) ?_); region⟩

set_option maxRecDepth 65536 in
/-- The function enters the loop. -/
theorem runStart (some : 0 < b.txs.val.length) (many : 296 * b.txs.val.length ≤ largeLimit)
    (now : UndoReady site lib cell 1748#64 spent D U v
      ⟨coreRV64ConnectBlockBase + 1748#64, u, heap⟩) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1748#64, u, heap⟩ fun out =>
      (out.pc = coreRV64ConnectBlockBase + 1810#64 ∧ out.regs 14 = v ∧
        readLE out.mem (r 11 + 80#64) 8 = v) ∧ BlockReady p H pow b (r 11) (r 12) c out.mem ∧
          ∃ F', RunState V lib cell r (mainContext s b) (K.wide (connectOutside r n) out.mem) F m
            (out.regs 8) 0 0 0 s.utxos spent F' (startOwn D U b.txs.val.length) 0 out.regs
              out.mem := by
  obtain ⟨-, ⟨regs, idle⟩, words, held, F', now⟩ := now
  dsimp only at regs idle words held now
  have stack := site.stack
  have small : b.txs.val.length < 2 ^ 32 := by
    unfold largeLimit at many
    omega
  obtain ⟨⟨five, u14, u11⟩, ready, gap, own, live, null⟩ := held
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectFrames_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have := congrArg BitVec.toNat (BitVec.self_eq_add_right.mp same)
    rw [toNat_small (by omega)] at this
    change _ = 0 at this
    omega
  rv_run code'
  rv_run code' 494
  refine leads_pause (known := fun mid => Changes (startSlots r) heap mid ∧
      RunNumbers r 0 0 0 mid ∧ readLE mid (r 2 - 2984#64) 8 = r 2 - 2176#64 ∧
        readLE mid (r 2 - 2976#64) 8 = 0#64 ∧ readLE mid (r 2 - 2968#64) 8 = r 2 - 2848#64)
    ⟨by region, ⟨by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, numbers, one, two, three⟩
  refine name_regs fun a regs' => ?_
  have a14 : a 14 = v := by subst regs'; exact u14
  have a21 : a 21 = 0#64 := by subst regs'; rfl
  replace regs : EarlyRegs r a := regs.after (by
    subst regs'
    clear u2 u11 u14
    rv_keeps)
  clear regs' u2 u11 u14 idle
  have parts : ∀ q ∈ startSlots r, Early r (frameBlocks D U b.txs.val.length) q := by
    rv_each ⟨early_locals (by region), early_calls (by region), early_slots (by region)⟩
  have inside : ∀ q ∈ startSlots r, Part q (connectStack r) := by
    rv_each ⟨by region, by region, by region⟩
  have since := now.since stores parts
  have same : Frozen p heap mid := changes_frozen stores (by
    rv_each ⟨by region, by region, by region⟩)
  replace ready := now.data (.head _) ready some since inside
  replace live : 1 < b.txs.val.length → U ≠ 0#64 ∧
      H.block mid U (24 * (b.txs.val.length - 1)) := fun more =>
    ⟨(live more).1, since.blocks _ _ (by omega) (live more).1 (live more).2 (by simp)⟩
  replace five := (site.ready.txs.header.first same 8 (by decide)).trans five
  obtain ⟨now, words⟩ := now.stored words stores same parts undoWords_part
    fun q mem => .inl (undoWords_slots q mem)
  have memory := now.memory words ⟨ready, gap, own, live, null⟩ some
  have chain := site.node.frozen now.state.over.same
  have pointer := (site.manager.first now.state.over.same 8 (by decide)).trans site.pointer
  unfold undoWords frameWords Slots at words
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at words
  obtain ⟨-, -, -, h₁, -, -, -, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := words
  refine .done ⟨⟨rfl, a14, five⟩, now.ready, F', ?_⟩
  refine {
    regs := ⟨regs.u2, rfl, regs.u9, a21, regs.u24, regs.u26, regs.kept⟩
    saved := ⟨now.state.saved, h₆, h₁₀, h₈,
      ⟨n, c, ⟨site.manager, pointer⟩, ⟨chain.chain, chain.params⟩, h₉⟩, one, two, three, h₇, h₂, h₃,
      h₄, h₁, h₅⟩
    numbers := numbers
    memory := memory
    caches := ⟨now.state.caches, .refl, fun _ _ _ _ => rfl⟩
    off := fun q mem => (List.mem_append.mp mem).elim (site.cached q) fun mem =>
      (site.gaps q mem).1 }

end BtcLean.Impl.ISA.RV64.Chain
