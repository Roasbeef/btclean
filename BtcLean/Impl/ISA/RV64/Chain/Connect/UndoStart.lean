import BtcLean.Impl.ISA.RV64.Chain.Connect.ClearData

/-!
# The size of the undo data in `ConnectBlock`

After the script check data the function prepares the undo data. It has one entry of 24 bytes for
each transaction apart from the coinbase.

Checked claims:

* `EarlyOpen.data`: the script check data survives steps on the stack.
* `undoStart`: the function stores the end of the script check data and an empty vector of heights,
  and it computes the number of the entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c D v : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' G T : List (Word × Nat)} {x : Option Hash256} {spent count k : Nat} {m mid heap : Memory}
  {site : ConnectSite B K r pow s b e rest n c t F m}

/-- The function has a block for `count` objects at `D`, and all of them are clear. -/
def DataReady (p : Permissions) (H : Heap (Data p)) (D : Word) (count : Nat) (heap : Memory) :
    Prop :=
  DataBlock p H D count heap ∧ Zeros heap D (296 * count)

/-- The objects survive a step on the stack. -/
theorem EarlyOpen.data (now : EarlyOpen site lib cell x spent F' G mid)
    (mem : (D, 296 * count) ∈ G) (ready : DataReady p H D count mid) (some : 0 < count)
    (step : Since H [] T k mid heap) (parts : ∀ q ∈ T, Part q (connectStack r)) :
    DataReady p H D count heap := by
  refine ⟨ready.1.since some step, fun i lt => ?_⟩
  exact (step.copy (now.state.mine _ mem) (fun q hit =>
    (now.state.over.away _ (.head _) _ (List.mem_append_right _ mem)).symm.mono (parts q hit)) i
      lt).trans (ready.2 i lt)

/-- The words of the frame with the end of the script check data and the empty vector of heights. -/
def emptyWords (C : ConnectContext) (c D : Word) (count : Nat) : List (Word × Word) :=
  (2192#64, dataEnd D count) :: (2176#64, 0#64) :: (2168#64, 0#64) :: (2160#64, 0#64) ::
    dataWords C c D count

/-- One less than a number. -/
theorem rows_less (some : 0 < count) (small : count < 2 ^ 32) :
    BitVec.ofNat 64 count + 18446744073709551615#64 = BitVec.ofNat 64 (count - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_small (a := count) (by omega),
    toNat_small (a := count - 1) (by omega)]
  change (count + 18446744073709551615) % 18446744073709551616 = _
  omega

/-- The words lie in the frame. -/
theorem emptyWords_part {C : ConnectContext} :
    ∀ w ∈ emptyWords C c D count, Part (r 2 - w.1, 8) (connectStack r) := by
  unfold emptyWords
  simp only [List.forall_mem_cons]
  exact ⟨by region, by region, by region, by region, dataWords_part⟩

/-- A range for called functions is not one of them. -/
theorem emptyWords_calls {C : ConnectContext} {q : Word × Nat}
    (part : Part q (r 2 - 1051696#64, 1048576)) :
    ∀ w ∈ emptyWords C c D count, Apart q (r 2 - w.1, 8) := by
  unfold emptyWords
  simp only [List.forall_mem_cons]
  exact ⟨Apart.mono (by region) part, Apart.mono (by region) part, Apart.mono (by region) part,
    Apart.mono (by region) part, dataWords_calls part⟩

/-- The registers and the memory at the test for the size of the block for the undo data. The
transactions start at `v`. -/
def UndoSized (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (D v : Word) (count : Nat)
    (q : Nat → Word) (heap : Memory) : Prop :=
  (q 12 = BitVec.ofNat 64 (count - 1) ∧ q 15 = r 2 - 4208#64) ∧
    (readLE heap (r 11 + 80#64) 8 = v ∧ q 14 = v ∧ q 11 = v + BitVec.ofNat 64 (16 * count)) ∧
      DataReady p H D count heap

set_option maxRecDepth 65536 in
/-- The function computes the number of the entries. -/
theorem undoStart (tools : EarlyTools B lib m) (some : 0 < b.txs.val.length)
    (many : 296 * b.txs.val.length ≤ largeLimit)
    (now : ClearAt site lib cell 1650#64 spent D b.txs.val.length
      ⟨coreRV64ConnectBlockBase + 1650#64, u, heap⟩) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1650#64, u, heap⟩ fun out => ∃ v,
      FrameAt site lib cell 1716#64 spent [(D, 296 * b.txs.val.length)]
        (emptyWords (mainContext s b) c D b.txs.val.length)
        (UndoSized p H r D v b.txs.val.length) out := by
  obtain ⟨-, ⟨regs, idle⟩, words, ⟨-, ready⟩, F', now⟩ := now
  replace ready : DataReady p H D b.txs.val.length heap := ready
  dsimp only at regs idle words now
  have stack := site.stack
  obtain ⟨⟨shown, fixed⟩, v, first, last, room, -⟩ :=
    VectorAt.frozen site.ready.txs now.state.over.same
  obtain ⟨-, limitShown, limitFixed, limit⟩ := (tools.limits.frozen now.state.over.same).words
  have stop : readLE heap (r 2 - 2944#64) 8 = dataEnd D b.txs.val.length :=
    words (2944#64, _) (.tail _ (.head _))
  obtain ⟨u2, -, u24, -, -⟩ := id regs
  have code' := connectFrames_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  have small : b.txs.val.length < 2 ^ 32 := by
    unfold largeLimit at many
    omega
  rw [add_sub_cancel_word, pointers_count small, rows_less some small, toNat_small (by omega),
    ite_eq_left (by omega)]
  refine leads_pause (known := fun mid =>
      Changes [(r 2 - 2192#64, 8), (r 2 - 2176#64, 24)] heap mid ∧
      readLE mid (r 2 - 2192#64) 8 = dataEnd D b.txs.val.length ∧
        readLE mid (r 2 - 2176#64) 8 = 0#64 ∧ readLE mid (r 2 - 2168#64) 8 = 0#64 ∧
          readLE mid (r 2 - 2160#64) 8 = 0#64 ∧ readLE mid (r 11 + 80#64) 8 = v)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, one, two, three, four, five⟩
  refine name_regs fun w regs' => ?_
  have w11 : w 11 = v + BitVec.ofNat 64 (16 * b.txs.val.length) := by subst regs'; rfl
  have w12 : w 12 = BitVec.ofNat 64 (b.txs.val.length - 1) := by subst regs'; rfl
  have w14 : w 14 = v := by subst regs'; rfl
  have w15 : w 15 = r 2 - 4208#64 := by subst regs'; rv_fact
  replace idle : w 21 = w 22 := by subst regs'; exact idle
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u24
    rv_keeps)
  clear regs' u2 u24
  have parts : ∀ q ∈ [(r 2 - 2192#64, 8), (r 2 - 2176#64, 24)],
      Early r [(D, 296 * b.txs.val.length)] q := by
    rv_each ⟨early_locals (by region), early_locals (by region)⟩
  replace ready := now.data (.head _) ready some (now.since stores parts) (by
    rv_each ⟨by region, by region⟩)
  obtain ⟨now, words⟩ := now.stored words stores (changes_frozen stores (by
    rv_each ⟨by region, by region⟩)) parts dataWords_part (by
      rv_each ⟨.inl (dataWords_edge (by region)), .inl (dataWords_gap (by region))⟩)
  refine .done ⟨v, rfl, ⟨regs, idle⟩, ?_, ⟨⟨w12, w15⟩, ⟨five, w14, w11⟩, ready⟩, F', now⟩
  unfold emptyWords Slots
  simp only [List.forall_mem_cons]
  exact ⟨one, two, three, four, words⟩

end BtcLean.Impl.ISA.RV64.Chain
