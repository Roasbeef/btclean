import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyBlocks
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyFlags

/-!
# The block for the script check data in `ConnectBlock`

Before its loop the function makes a vector with one object of 296 bytes for each transaction.

Checked claims:

* `connectHeaders`: the function clears the header of the undo data, and it stores a null pointer
  for the queue of the workers.
* `connectData`: it requests the block of the vector.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {spent total : Nat}
  {m heap : Memory}

/-- The words of the frame that the function has stored for the loop: the flags, the choice for the
relative locks, the option for scripts, the parameters, the queue, and the header of the undo
data. -/
def startWords (C : ConnectContext) (c : Word) : List (Word × Word) :=
  [(3040#64, flagArgument C.flags), (2960#64, if C.enforce then 1#64 else 0#64), (3000#64, 1#64),
    (3024#64, c), (3032#64, 0#64), (2224#64, 0#64), (2216#64, 0#64), (2208#64, 0#64)]

/-- The function is at the offset `o` before its loop. It has the blocks `G`, and its frame has the
words `words`. The claim `hold` is about the registers and the memory there. -/
def FrameAt (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (o : Word) (spent : Nat) (G : List (Word × Nat)) (words : List (Word × Word))
    (hold : (Nat → Word) → Memory → Prop) : State → Prop :=
  Reached (coreRV64ConnectBlockBase + o) fun u heap => (EarlyRegs r u ∧ u 21 = u 22) ∧
    Slots r words heap ∧ hold u heap ∧ ∃ F', EarlyOpen site lib cell none spent F' G heap

/-- The words lie in the frame. -/
theorem startWords_part {C : ConnectContext} :
    ∀ w ∈ startWords C c, Part (r 2 - w.1, 8) (connectStack r) := by
  unfold startWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region⟩

/-- A range among the local objects from the data for the script checks on is not one of them. -/
theorem startWords_apart {C : ConnectContext} {q : Word × Nat}
    (part : Part q (r 2 - 2200#64, 2080)) :
    ∀ w ∈ startWords C c, Apart q (r 2 - w.1, 8) := by
  refine fun w mem => Apart.mono ?_ part
  revert w
  unfold startWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region⟩

/-- Nor is a range among the slots after that for the relative locks. -/
theorem startWords_slots {C : ConnectContext} {q : Word × Nat} (part : Part q
    (r 2 - 2952#64, 728)) : ∀ w ∈ startWords C c, Apart q (r 2 - w.1, 8) := by
  refine fun w mem => Apart.mono ?_ part
  revert w
  unfold startWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region⟩

/-- Nor is a range for called functions. -/
theorem startWords_calls {C : ConnectContext} {q : Word × Nat}
    (part : Part q (r 2 - 1051696#64, 1048576)) :
    ∀ w ∈ startWords C c, Apart q (r 2 - w.1, 8) := by
  refine fun w mem => Apart.mono ?_ part
  revert w
  unfold startWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region⟩

set_option maxRecDepth 65536 in
/-- The function clears the header of the undo data, and it has no queue. -/
theorem connectHeaders (site : ConnectSite B K r pow s b e rest n c t F m) (regs : EarlyRegs r u)
    (held : EarlyHeld r c y u heap) (flags : FlagsSlot r (mainContext s b) heap)
    (locks : LocksSlot r (mainContext s b) heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1278#64, u, heap⟩
      (FrameAt site lib cell 1360#64 spent [] (startWords (mainContext s b) c)
        fun _ _ => True) := by
  have stack := site.stack
  have params := held.2.1.params
  have on := held.2.2
  have idle := held.1
  unfold ScriptsOn at on
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2224#64, 24)] heap mid ∧
    readLE mid (r 2 - 2224#64) 8 = 0#64 ∧ readLE mid (r 2 - 2216#64) 8 = 0#64 ∧
      readLE mid (r 2 - 2208#64) 8 = 0#64) ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, zero₁, zero₂, zero₃⟩
  refine name_regs fun w regs' => ?_
  replace idle : w 21 = w 22 := by subst regs'; exact idle
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2
    rv_keeps)
  clear regs' u2
  obtain ⟨now, words⟩ := now.stored (words := [(3040#64, flagArgument (mainContext s b).flags),
      (2960#64, if (mainContext s b).enforce then 1#64 else 0#64), (3000#64, 1#64),
      (3024#64, c)]) (by
      unfold Slots
      rv_each ⟨flags, locks, on, params⟩) stores
    (changes_frozen stores (by simpa using by region)) (by simpa using early_locals (by region))
    (by rv_each ⟨by region, by region, by region, by region⟩)
    (by
      simp only [List.mem_singleton, forall_eq]
      exact .inl (by rv_each ⟨by region, by region, by region, by region⟩))
  clear stores flags locks on params held
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectFrames_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  have code' := connectQueues_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 3032#64, 8)] mid out ∧
    readLE out (r 2 - 3032#64) 8 = 0#64) ⟨by region, by rv_fact⟩ ?_
  rintro out ⟨stores, queue⟩
  obtain ⟨now, words⟩ := now.stored (words := [(3040#64, flagArgument (mainContext s b).flags),
      (2960#64, if (mainContext s b).enforce then 1#64 else 0#64), (3000#64, 1#64),
      (3024#64, c), (2224#64, 0#64), (2216#64, 0#64), (2208#64, 0#64)]) (by
      unfold Slots at words ⊢
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true] at words
      obtain ⟨flags, locks, on, params⟩ := words
      rv_each ⟨flags, locks, on, params, zero₁, zero₂, zero₃⟩) stores
    (changes_frozen stores (by simpa using by region)) (by simpa using early_locals (by region))
    (by rv_each ⟨by region, by region, by region, by region, by region, by region, by region⟩)
    (by
      simp only [List.mem_singleton, forall_eq]
      exact .inl (by
        rv_each ⟨by region, by region, by region, by region, by region, by region, by region⟩))
  refine .done ⟨rfl, ⟨regs, idle⟩, ?_, trivial, F', now⟩
  unfold Slots startWords at *
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at words
  obtain ⟨flags, locks, on, params, zeros⟩ := words
  rv_each ⟨flags, locks, on, params, queue, zeros⟩

/-- The number of the shared pointers in a vector. -/
theorem pointers_count {count : Nat} (small : count < 2 ^ 32) :
    (BitVec.ofNat 64 (16 * count)).sshiftRight 4 = BitVec.ofNat 64 count := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small (by omega), toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  omega

set_option maxRecDepth 65536 in
/-- The function requests the block for the script check data. -/
theorem connectData (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + units (296 * b.txs.val.length) ≤ total) (some : 0 < b.txs.val.length)
    (many : 296 * b.txs.val.length ≤ largeLimit) (regs : EarlyRegs r u) (idle : u 21 = u 22)
    (words : Slots r (startWords (mainContext s b) c) heap)
    (now : EarlyOpen site lib cell none spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1360#64, u, heap⟩ fun out => ∃ D,
      FrameAt site lib cell 1440#64 (spent + units (296 * b.txs.val.length))
        [(D, 296 * b.txs.val.length)] (startWords (mainContext s b) c)
        (fun q heap => q 8 = BitVec.ofNat 64 (296 * b.txs.val.length) ∧ q 10 = D ∧
          (D ≠ 0#64 ∧ H.block heap D (296 * b.txs.val.length)) ∧
          Owned p.readable p.writable 16 (D, 296 * b.txs.val.length)) out := by
  have stack := site.stack
  obtain ⟨⟨shown, fixed⟩, d, first, last, room, -⟩ :=
    VectorAt.frozen site.ready.txs now.state.over.same
  obtain ⟨⟨limitShown, -, limit⟩, -⟩ := (tools.limits.frozen now.state.over.same).words
  obtain ⟨u2, -, u24, -, -⟩ := id regs
  have code' := connectFrames_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  unfold largeLimit at many
  have count := pointers_count (count := b.txs.val.length) (by omega)
  have live : BitVec.ofNat 64 b.txs.val.length ≠ 0#64 := fun zero => by
    have := congrArg BitVec.toNat zero
    rw [toNat_small (by omega)] at this
    change _ = 0 at this
    omega
  rw [add_sub_cancel_word, count, toNat_small (by omega), ite_eq_left (by omega)]
  rv_run code'
  refine leads_branch (fun yes => absurd yes live) fun _ => ?_
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2200#64, 24)] heap mid) (by region) ?_
  intro mid stores
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1440#64 := by subst regs'; rfl
  have size : BitVec.ofNat 64 b.txs.val.length * 296#64 =
      BitVec.ofNat 64 (296 * b.txs.val.length) := by
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  have w8 : w 8 = BitVec.ofNat 64 (296 * b.txs.val.length) := by subst regs'; exact size
  have w10 : w 10 = BitVec.ofNat 64 (296 * b.txs.val.length) := by subst regs'; exact size
  replace idle : w 21 = w 22 := by subst regs'; exact idle
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u24
    rv_keeps)
  clear regs' u2 u24 size live count first last room limit shown fixed limitShown
  obtain ⟨now, words⟩ := now.stored words stores (changes_frozen stores (by simpa using by region))
    (by simpa using early_locals (by region)) startWords_part (by
      simp only [List.mem_singleton, forall_eq]
      exact .inl (startWords_apart (by region)))
  clear stores
  have low : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  obtain ⟨k, enough⟩ := now.state.over.room all few
  have call := leads_new (r := w) (m := mid) (n := 296 * b.txs.val.length) tools.cover
    (by rw [w1]; decide) (by rw [low]; region) w10 (by omega) (by unfold largeLimit; omega)
    ⟨k, V.room_heap enough⟩
  refine leads_handed call now.state.saved.host.keep ?_
  rw [w1, low]
  intro q out top kept _ grant still
  have since := Since.grant grant
  obtain ⟨now, words⟩ := now.moved words since still (new := [(q 10, 296 * b.txs.val.length)])
    (by simpa using early_calls (by region))
    (by simpa using ⟨unused_grant grant, Heap.block_owned grant.live⟩) startWords_part (by
      simp only [List.mem_singleton, forall_eq]
      exact .inl (startWords_calls (by region)))
  replace regs := regs.after (w := q) (by rv_keeps)
  refine .done ⟨q 10, rfl, ⟨regs, ?_⟩, words, ⟨(kept 8 (by decide)).trans w8,
    rfl, ⟨grant.nonzero, grant.live⟩, granted_own grant⟩, F', now⟩
  exact (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)

end BtcLean.Impl.ISA.RV64.Chain
