import BtcLean.Impl.ISA.RV64.Chain.Connect.UndoStart

/-!
# The block for the undo data in `ConnectBlock`

Checked claims:

* `undoRoom`: the function requests a block with 24 bytes for each transaction apart from the
  coinbase, and it stores an empty vector with this block. Without such transactions it requests
  nothing.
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

/-- The words of the frame that stay the same from here on. -/
def frameWords (C : ConnectContext) (c D : Word) (count : Nat) : List (Word × Word) :=
  [(2192#64, dataEnd D count), (2176#64, 0#64), (2168#64, 0#64), (2160#64, 0#64), (2952#64, D),
    (2944#64, dataEnd D count), (2200#64, D), (2184#64, dataEnd D count),
    (3040#64, flagArgument C.flags), (2960#64, if C.enforce then 1#64 else 0#64), (3000#64, 1#64),
    (3024#64, c), (3032#64, 0#64)]

/-- The words with an empty vector for the undo data at `U`. -/
def undoWords (C : ConnectContext) (c D : Word) (count : Nat) (U : Word) : List (Word × Word) :=
  (2224#64, U) :: (2216#64, U) :: (2208#64, U + BitVec.ofNat 64 (24 * (count - 1))) ::
    frameWords C c D count

/-- They are among the words that the function has stored. -/
theorem frameWords_of {C : ConnectContext} (words : Slots r (emptyWords C c D count) heap) :
    Slots r (frameWords C c D count) heap ∧ readLE heap (r 2 - 2224#64) 8 = 0#64 ∧
      readLE heap (r 2 - 2216#64) 8 = 0#64 ∧ readLE heap (r 2 - 2208#64) 8 = 0#64 := by
  unfold Slots emptyWords dataWords startWords at words
  unfold Slots frameWords
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at words ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩ := words
  exact ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, h₁₄, h₁₅, h₁₆⟩

/-- The words lie in the frame. -/
theorem frameWords_part {C : ConnectContext} :
    ∀ w ∈ frameWords C c D count, Part (r 2 - w.1, 8) (connectStack r) := by
  unfold frameWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region,
    by region, by region, by region, by region, by region⟩

/-- The header of the undo data is not one of them. -/
theorem frameWords_undo {C : ConnectContext} :
    ∀ w ∈ frameWords C c D count, Apart (r 2 - 2224#64, 24) (r 2 - w.1, 8) := by
  unfold frameWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region,
    by region, by region, by region, by region, by region⟩

/-- A range for called functions is not one of them. -/
theorem frameWords_calls {C : ConnectContext} {q : Word × Nat}
    (part : Part q (r 2 - 1051696#64, 1048576)) :
    ∀ w ∈ frameWords C c D count, Apart q (r 2 - w.1, 8) := by
  refine fun w mem => Apart.mono ?_ part
  revert w
  unfold frameWords
  rv_each ⟨by region, by region, by region, by region, by region, by region, by region, by region,
    by region, by region, by region, by region, by region⟩

/-- The blocks of the function. -/
abbrev frameBlocks (D U : Word) (count : Nat) : List (Word × Nat) :=
  [(D, 296 * count), (U, 24 * (count - 1))]

/-- The two blocks after the request. The block for the undo data starts at `U`. -/
def UndoHeld (p : Permissions) (H : Heap (Data p)) (D U : Word) (count : Nat) (heap : Memory) :
    Prop :=
  DataReady p H D count heap ∧ Apart (D, 296 * count) (U, 24 * (count - 1)) ∧
    Owned p.readable p.writable 8 (U, 24 * (count - 1)) ∧
      (1 < count → U ≠ 0#64 ∧ H.block heap U (24 * (count - 1))) ∧ (count ≤ 1 → U = 0#64)

/-- The registers and the memory after the request. The transactions start at `v`. -/
def UndoOpen (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (D U v : Word) (count : Nat)
    (q : Nat → Word) (heap : Memory) : Prop :=
  (readLE heap (r 11 + 80#64) 8 = v ∧ q 14 = v ∧ q 11 = v + BitVec.ofNat 64 (16 * count)) ∧
    UndoHeld p H D U count heap

/-- The function is at the start of the loop and has both blocks. -/
def UndoReady (site : ConnectSite B K r pow s b e rest n c t F m) (lib : Library) (cell : Word)
    (o : Word) (spent : Nat) (D U v : Word) : State → Prop :=
  FrameAt site lib cell o spent (frameBlocks D U b.txs.val.length)
    (undoWords (mainContext s b) c D b.txs.val.length U) (UndoOpen p H r D U v b.txs.val.length)

set_option maxRecDepth 65536 in
/-- The function compares the size of the block with the number of the entries. -/
theorem undoTest (some : 0 < b.txs.val.length) (many : 296 * b.txs.val.length ≤ largeLimit)
    (now : FrameAt site lib cell 1716#64 spent [(D, 296 * b.txs.val.length)]
        (emptyWords (mainContext s b) c D b.txs.val.length)
        (UndoSized p H r D v b.txs.val.length)
      ⟨coreRV64ConnectBlockBase + 1716#64, u, heap⟩) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1716#64, u, heap⟩ fun out =>
      1 < b.txs.val.length ∧ FrameAt site lib cell 4334#64 spent [(D, 296 * b.txs.val.length)]
        (emptyWords (mainContext s b) c D b.txs.val.length)
        (fun q heap => q 16 = 0#64 ∧ UndoSized p H r D v b.txs.val.length q heap) out ∨
      UndoReady site lib cell 1748#64 spent D 0#64 v out := by
  obtain ⟨-, ⟨regs, idle⟩, words, ⟨⟨u12, u15⟩, ⟨five, u14, u11⟩, ready⟩, F', now⟩ := now
  dsimp only at regs idle words u12 u15 five u14 u11 ready now
  have stack := site.stack
  obtain ⟨fixed, zero₁, zero₂, zero₃⟩ := frameWords_of words
  have small : b.txs.val.length < 2 ^ 32 := by
    unfold largeLimit at many
    omega
  have thirds := (site.ready.inverses.frozen now.state.over.same).words.2.2.1
  have code' := connectFrames_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  have none (y : Word) : (0#64).sshiftRight 3 * y = 0#64 := by
    rw [show (0#64).sshiftRight 3 = 0#64 from rfl, BitVec.zero_mul]
  rw [none, toNat_small (a := b.txs.val.length - 1) (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done (.inl ⟨?_, rfl, ⟨regs.after (by rv_keeps), idle⟩, words,
      ⟨rfl, ⟨u12, u15⟩, ⟨five, u14, u11⟩, ready⟩, F', now⟩)
    change 0 < _ at yes
    omega
  · have one : b.txs.val.length = 1 := by
      change ¬ 0 < _ at no
      omega
    refine .done (.inr ⟨rfl, ⟨regs.after (by rv_keeps), idle⟩, ?_, ⟨⟨five, u14, u11⟩, ready,
      ?_, ?_, fun more => by omega, fun _ => rfl⟩, F', ?_⟩)
    · unfold undoWords Slots
      simp only [List.forall_mem_cons]
      refine ⟨zero₁, zero₂, ?_, fixed⟩
      rw [one]
      exact zero₃
    · rw [one]
      exact fun x _ => Nat.not_lt_zero _
    · rw [one]
      exact ⟨⟨rfl, by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩,
        by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩
    · rw [one] at now ⊢
      have := now.build (new := [(0#64, 0)]) .refl .refl (T := []) (by simp) (by
        rintro g mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨fun x hit => absurd hit (Nat.not_lt_zero _), fun i lt => absurd lt
          (Nat.not_lt_zero i)⟩)
      exact this

set_option maxRecDepth 65536 in
/-- The function requests the block. -/
theorem undoAsk (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + units (24 * (b.txs.val.length - 1)) ≤ total)
    (many : 296 * b.txs.val.length ≤ largeLimit) (more : 1 < b.txs.val.length)
    (now : FrameAt site lib cell 4334#64 spent [(D, 296 * b.txs.val.length)]
        (emptyWords (mainContext s b) c D b.txs.val.length)
        (fun q heap => q 16 = 0#64 ∧ UndoSized p H r D v b.txs.val.length q heap)
      ⟨coreRV64ConnectBlockBase + 4334#64, u, heap⟩) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4334#64, u, heap⟩ fun out => ∃ U,
      UndoReady site lib cell 1748#64 (spent + units (24 * (b.txs.val.length - 1))) D U v out := by
  obtain ⟨-, ⟨regs, idle⟩, words, ⟨u16, ⟨u12, u15⟩, ⟨five, -, -⟩, ready⟩, F', now⟩ := now
  dsimp only at regs idle words u12 u15 u16 five ready now
  have stack := site.stack
  obtain ⟨-, -, zero, -⟩ := frameWords_of words
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectReserves_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  have size : (BitVec.ofNat 64 (b.txs.val.length - 1) <<< 1 +
      BitVec.ofNat 64 (b.txs.val.length - 1)) <<< 3 =
        BitVec.ofNat 64 (24 * (b.txs.val.length - 1)) := by
    rw [BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 (b.txs.val.length - 1) = y
    bv_decide
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4364#64 := by subst regs'; rfl
  have w8 : w 8 = BitVec.ofNat 64 (24 * (b.txs.val.length - 1)) := by subst regs'; exact size
  have w10 : w 10 = BitVec.ofNat 64 (24 * (b.txs.val.length - 1)) := by subst regs'; exact size
  have w18 : w 18 = 0#64 := by subst regs'; rfl
  replace idle : w 21 = w 22 := by subst regs'; exact idle
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u12 u15 u16
    rv_keeps)
  clear regs' u2 u12 u15 u16 size zero
  have low : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  obtain ⟨k, enough⟩ := now.state.over.room all few
  have call := leads_new (r := w) (m := heap) (n := 24 * (b.txs.val.length - 1)) tools.cover
    (by rw [w1]; decide) (by rw [low]; region) w10 (by omega) (by omega)
    ⟨k, V.room_heap enough⟩
  refine leads_handed call now.state.saved.host.keep ?_
  rw [w1, low]
  intro q out top kept _ grant still
  have since := Since.grant grant
  have gap := (unused_grant grant).apart (now.state.mine _ (.head _))
  replace ready := now.data (.head _) ready (by omega) since (by simpa using by region)
  have five' : readLE out (r 11 + 80#64) 8 = v :=
    (site.ready.txs.header.first still 8 (by decide)).trans five
  obtain ⟨now, words⟩ := now.moved words since still (new := [(q 10, 24 * (b.txs.val.length - 1))])
    (by simpa using early_calls (by region))
    (by simpa using ⟨unused_grant grant, Heap.block_owned grant.live⟩) emptyWords_part (by
      simp only [List.mem_singleton, forall_eq]
      exact .inl (emptyWords_calls (by region)))
  replace regs := regs.after (w := q) (by rv_keeps)
  replace idle : q 21 = q 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  have q8 := (kept 8 (by decide)).trans w8
  have q18 := (kept 18 (by decide)).trans w18
  have own : Owned p.readable p.writable 8 (q 10, 24 * (b.txs.val.length - 1)) := by
    obtain ⟨⟨aligned, read⟩, write⟩ := granted_own grant
    exact ⟨⟨by omega, read⟩, write⟩
  have live : q 10 ≠ 0#64 ∧ H.block out (q 10) _ := ⟨grant.nonzero, grant.live⟩
  clear top kept w1 w8 w10 w18 low enough call since still grant five
  obtain ⟨fixed, zero₁, zero₂, zero₃⟩ := frameWords_of words
  clear words
  obtain ⟨u2, -, u24, -, -⟩ := id regs
  obtain ⟨⟨shown, fixed'⟩, v', first, last, room, -⟩ :=
    VectorAt.frozen site.ready.txs now.state.over.same
  obtain rfl : v' = v := first.symm.trans five'
  have code' := connectReserves_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2224#64, 24)] out mid ∧
      readLE mid (r 2 - 2224#64) 8 = q 10 ∧ readLE mid (r 2 - 2216#64) 8 = q 10 ∧
        readLE mid (r 2 - 2208#64) 8 = q 10 + BitVec.ofNat 64 (24 * (b.txs.val.length - 1)))
    ⟨by region, by rv_fact, by rv_fact, by rw [BitVec.add_comm (q 10)]; rv_fact⟩ ?_
  rintro mid ⟨stores, one, two, three⟩
  refine name_regs fun a regs' => ?_
  have a11 : a 11 = v' + BitVec.ofNat 64 (16 * b.txs.val.length) := by subst regs'; rfl
  have a14 : a 14 = v' := by subst regs'; rfl
  replace idle : a 21 = a 22 := by subst regs'; exact idle
  replace regs : EarlyRegs r a := regs.after (by
    subst regs'
    clear u2 u24 q8 q18
    rv_keeps)
  clear regs' u2 u24 q8 q18 first last room shown fixed' zero₁ zero₂ zero₃
  have parts : ∀ g ∈ [(r 2 - 2224#64, 24)], Early r [(D, 296 * b.txs.val.length),
      (q 10, 24 * (b.txs.val.length - 1))] g := by simpa using early_locals (by region)
  have since := now.since stores parts
  have same : Frozen p out mid := changes_frozen stores (by simpa using by region)
  replace ready := now.data (.head _) ready (by omega) since (by simpa using by region)
  replace live := And.intro live.1 (since.blocks _ _ (by omega) live.1 live.2 (by simp))
  have five := (site.ready.txs.header.first same 8 (by decide)).trans five'
  obtain ⟨now, words⟩ := now.stored fixed stores same parts frameWords_part (by
    simp only [List.mem_singleton, forall_eq]
    exact .inl frameWords_undo)
  refine .done ⟨q 10, rfl, ⟨regs, idle⟩, ?_, ⟨⟨five, a14, a11⟩, ready, gap.symm, own,
    fun _ => live, fun one => by omega⟩, F', now⟩
  unfold undoWords Slots
  simp only [List.forall_mem_cons]
  exact ⟨one, two, three, words⟩

end BtcLean.Impl.ISA.RV64.Chain
