import BtcLean.Consensus.BlockReward
import BtcLean.Impl.ISA.RV64.Chain.Connect.BlockCount
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndTotal
import BtcLean.Impl.ISA.RV64.Chain.ValueOut

/-!
# The amount of the coinbase in `ConnectBlock`

Checked claims:

* `halved_word`: the shift of the code is the subsidy of the block.
* `endReward`: the function compares the outputs of the coinbase with the fees and the subsidy. It
  goes on exactly if the coinbase does not have more.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u w : Nat → Word} {a cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {fees spent k len : Nat}
  {m mid heap out : Memory} {o : RunOwn} {site : ConnectSite B K r pow s b e rest n c t F m}
  {x y : Option Hash256} {post : State → Prop}

/-- The limit for the amount of the coinbase. -/
abbrev blockReward (s : ChainState) (fees : Nat) : Nat :=
  fees + Consensus.blockSubsidy ChainParams.mainnet.subsidyHalvingInterval s.height

/-- A division of two small numbers with 32 bits. -/
theorem quotient_half {i j : Nat} (hi : i < 2 ^ 31) (hj : j < 2 ^ 31) (some : 0 < j) :
    (quotient true ((BitVec.ofNat 64 i).setWidth 32) ((BitVec.ofNat 64 j).setWidth 32)).signExtend
      64 = BitVec.ofNat 64 (i / j) := by
  have half (k : Nat) : (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have small : i / j < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.div_le_self i j) hi
  have low (k : Nat) (lt : k < 2 ^ 31) : (BitVec.ofNat 32 k).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have nonzero : ¬BitVec.ofNat 32 j = 0 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (Nat.ne_of_gt some)
  rw [half, half, quotient, ite_eq_right nonzero, ite_eq_left rfl, BitVec.sdiv_eq, low i hi,
    low j hj]
  rw [show BitVec.udiv (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) = BitVec.ofNat 32 (i / j) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega)]]
  exact signed_small small

/-- The subsidy after `h` halvings, as the code computes it. -/
theorem halved_word {h : Nat} (few : h < 64) :
    (5000000000#64).sshiftRight (BitVec.ofNat 64 h &&& 63#64).toNat + BitVec.ofNat 64 fees =
      BitVec.ofNat 64 (fees + (50 * Consensus.coin) >>> h) := by
  have all : ∀ i : Fin 64, (5000000000#64).sshiftRight (BitVec.ofNat 64 i.val &&& 63#64).toNat =
      BitVec.ofNat 64 ((50 * Consensus.coin) >>> i.val) := by decide +kernel
  rw [all ⟨h, few⟩, Nat.add_comm fees, BitVec.ofNat_add]

/-- The memory after a store to the slot of the fees. -/
theorem EndOpen.count (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (stores : Changes [(r 2 - 2992#64, 8)] heap out) (same : Frozen p heap out) :
    EndOpen site lib cell x coins spent F' o len out ∧
      BlockReady p H pow b (r 11) (r 12) c out := by
  have mem : (r 2 - 2992#64, 8) ∈ connectVaried r := by simp [connectVaried]
  have part := connectKept_part _ (List.mem_append_right (connectFixed r) mem)
  have own : H.Owned heap (connectStack r).1 (connectStack r).2 := now.memory.over.mine _ (.head _)
  have step : Since H [] [(r 2 - 2992#64, 8)] 0 heap out :=
    .changes stores (List.forall_mem_singleton.mpr (taken_part own part))
  have clear : ∀ q ∈ [] ++ [(r 2 - 2992#64, 8)], ∀ f ∈ F', Apart q f := by
    rw [List.nil_append]
    exact List.forall_mem_singleton.mpr fun f inside => ((now.memory.over.away _ (.head _) f
      (List.mem_append_left _ inside)).mono_right part).symm
  have through : Through H (V.room (r 14)) F' _ 0 heap out :=
    step.beside (V.room_after now.memory.over.view step same (by simp) clear)
  refine ⟨⟨now.saved.copied same fun q inside => changes_copy stores
      (List.forall_mem_singleton.mpr (connectVaried_apart _ mem q inside)),
    now.memory.beside step same (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)
      (List.forall_mem_singleton.mpr ⟨by region, by region⟩),
    K.after now.caches same fun q inside => changes_copy stores (List.forall_mem_singleton.mpr
      ((site.cached q inside).symm.mono part)), fun h mem =>
        B.after (now.best h mem) now.memory.over.view step same (by simp) clear⟩, ?_⟩
  exact now.ready ready through same (List.forall_mem_singleton.mpr (.inr
    ⟨(site.gaps _ flags_outside).1.symm.mono part, (site.gaps _ verdict_outside).1.symm.mono part⟩))

/-- The frame has the address of the network parameters. -/
theorem EndOpen.params (now : EndOpen site lib cell x coins spent F' o len heap) :
    readLE heap (r 2 - 3024#64) 8 = c := by
  obtain ⟨a, d, ⟨-, one⟩, ⟨-, two⟩, slot⟩ := now.saved.params
  obtain rfl := one.symm.trans now.pointer
  exact slot.trans (two.symm.trans (site.node.frozen now.memory.over.same).params)

set_option maxRecDepth 65536 in
/-- The function adds the subsidy to the fees. -/
theorem endSubsidy (regs : EarlyRegs r u) (u15 : u 15 = readLE m (r 11 + 80#64) 8)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (slot : readLE heap (r 2 - 2992#64) 8 = BitVec.ofNat 64 fees) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 3754#64, u, heap⟩
      (EndAt site lib cell x coins spent o len 3794#64 fun q out =>
        q 15 = readLE m (r 11 + 80#64) 8 ∧ BlockReady p H pow b (r 11) (r 12) c out ∧
          readLE out (r 2 - 2992#64) 8 = BitVec.ofNat 64 (blockReward s fees)) := by
  have stack := site.stack
  obtain ⟨⟨links, -⟩, -, -, low, -, -, -, height, -⟩ := (site.branch.1.frozen now.memory.over.same)
  rw [← site.tip] at links height
  have rules := site.rules.frozen now.memory.over.same
  obtain ⟨given, -⟩ := rules.given
  have interval := rules.interval
  have params := now.params
  have u26 := regs.u26
  have u2 := regs.u2
  have code' := connectRewards_loaded (now.saved.code .connectBlock)
  have height : s.height = rest.length := by
    rw [ChainState.height, ← site.chain, Branch.headers, List.length_map]
  rv_run code'
  have few : rest.length / ChainParams.mainnet.subsidyHalvingInterval ≤ rest.length :=
    Nat.div_le_self _ _
  rw [quotient_half low (by decide) (by decide), toInt_small (by omega)]
  refine leads_branch (fun many => ?_) fun lt => ?_
  · refine .done ⟨rfl, regs.after (by clear u2 u15 u26; rv_keeps), ⟨by rv_fact, ready, ?_⟩, F',
      now⟩
    rw [blockReward, Consensus.blockSubsidy, height, ite_eq_left (by omega), Nat.add_zero]
    exact slot
  · have few : rest.length / ChainParams.mainnet.subsidyHalvingInterval < 64 := by omega
    rw [blockReward, Consensus.blockSubsidy, height, ite_eq_right (by omega)]
    generalize rest.length / ChainParams.mainnet.subsidyHalvingInterval = h at *
    rv_run code' 40
    rw [halved_word few]
    refine leads_pause (known := fun out => Changes [(r 2 - 2992#64, 8)] heap out ∧
      readLE out (r 2 - 2992#64) 8 = BitVec.ofNat 64 (fees + (50 * Consensus.coin) >>> h))
      ⟨by region, by rv_fact⟩ ?_
    rintro out ⟨stores, slot⟩
    obtain ⟨now, ready⟩ := now.count ready stores
      (changes_frozen stores (by simpa using by region))
    exact .done ⟨rfl, regs.after (by clear u2 u15 u26; rv_keeps), ⟨by rv_fact, ready, slot⟩, F',
      now⟩

/-- What the function knows at both ends of the comparison: the limit is in the frame. -/
def AtReward (_ : ConnectSite B K r pow s b e rest n c t F m) (fees : Nat) (_ : Nat → Word)
    (heap : Memory) : Prop :=
  BlockReady p H pow b (r 11) (r 12) c heap ∧
    readLE heap (r 2 - 2992#64) 8 = BitVec.ofNat 64 (blockReward s fees)

set_option maxRecDepth 65536 in
/-- The function compares the outputs of the coinbase with the limit. -/
theorem endReward (regs : EarlyRegs r u) (u15 : u 15 = readLE m (r 11 + 80#64) 8)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (slot : readLE heap (r 2 - 2992#64) 8 = BitVec.ofNat 64 (blockReward s fees))
    (under : fees ≤ Consensus.maxMoney) (pass : Consensus.checkBlockRule.check b = true) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 3794#64, u, heap⟩ fun out =>
      (Consensus.coinbaseValueOut b ≤ blockReward s fees ∧
          EndAt site lib cell x coins spent o len 6868#64 (AtReward site fees) out) ∨
        (blockReward s fees < Consensus.coinbaseValueOut b ∧
          EndAt site lib cell x coins spent o len 3844#64 (fun q out =>
            q 15 = r 2 - 4208#64 ∧ AtReward site fees q out) out) := by
  have stack := site.stack
  obtain ⟨some, -⟩ := checked_count pass
  obtain ⟨tx, txs, list⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp some)
  have range : tx.valueOut ≤ Consensus.maxMoney := by
    obtain ⟨-, -, -, all, -⟩ := (Consensus.checkBlockRule_check_iff b).mp pass
    exact (all tx (list ▸ .head _)).2.2.2.1
  have value : Consensus.coinbaseValueOut b = tx.valueOut := by
    rw [Consensus.coinbaseValueOut, list]
    rfl
  have limit : blockReward s fees < 2 ^ 62 := by
    have := Consensus.blockSubsidy_le_initial ChainParams.mainnet.subsidyHalvingInterval s.height
    unfold blockReward
    unfold Consensus.maxMoney Consensus.coin at *
    omega
  rw [value]
  obtain ⟨start, first, -, -, rows⟩ := (site.ready.txs.frozen now.memory.over.same).rows
  obtain ⟨⟨shown, fixed⟩, a, ptr, object⟩ := rows.at some
  simp only [list, List.getElem_cons_zero] at object
  rw [Nat.mul_zero, BitVec.add_zero] at ptr shown fixed
  replace u15 : u 15 = start := u15.trans
    ((site.ready.txs.header.first now.memory.over.same 8 (by decide)).symm.trans first)
  have u2 := regs.u2
  have code' := connectRewards_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2800#64, 8)] heap mid ∧
    readLE mid (r 2 - 2800#64) 8 = BitVec.ofNat 64 (blockReward s fees) ∧ TxAt p a tx mid)
    ⟨by region, by rv_fact, object⟩ ?_
  clear object
  rintro mid ⟨stores, copied, object⟩
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 3824#64 := by subst regs'; rfl
  have w8 : w 8 = 4096#64 := by subst regs'; rv_fact
  have w10 : w 10 = a := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u15
    rv_keeps)
  clear regs' u2 u15
  have still := changes_frozen (p := p) stores (by simpa using by region)
  replace slot : readLE mid (r 2 - 2992#64) 8 = BitVec.ofNat 64 (blockReward s fees) :=
    (read_copied (changes_copy stores (by simpa using by region))).trans slot
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl (scratch_locals (by region))))
  have low : w 2 - 128#64 = r 2 - 3248#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_valueOut (r := w) (tx := tx) now.saved.host now.saved.code
    ready.money (by rw [w1]; decide) (by rw [low]; region) (w10 ▸ object) range
  clear stores still shown fixed ptr first rows code'
  refine leads_after call now.saved.host.keep ?_
  rw [w1, low]
  intro q out top kept stores result still
  replace copied : readLE out (r 2 - 2800#64) 8 = BitVec.ofNat 64 (blockReward s fees) :=
    (read_copied (changes_copy stores (by simpa using by region))).trans copied
  replace slot : readLE out (r 2 - 2992#64) 8 = BitVec.ofNat 64 (blockReward s fees) :=
    (read_copied (changes_copy stores (by simpa using by region))).trans slot
  obtain ⟨now, ready⟩ := now.fresh ready stores still
    (List.forall_mem_singleton.mpr (.inl (scratch_calls (by region))))
  have q8 := (kept 8 (by decide)).trans w8
  replace regs := regs.after (w := q) (by rv_keeps)
  clear call w1 w8 w10 low kept top stores still
  have u2 := regs.u2
  have code' := connectRewards_loaded (now.saved.code .connectBlock)
  rv_run code'
  rw [toInt_small (by unfold Consensus.maxMoney at range; omega),
    toInt_small (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done (.inl ⟨by omega, rfl, regs.after (by clear u2 q8 result; rv_keeps),
      ⟨ready, slot⟩, F', now⟩)
  · refine .done (.inr ⟨by omega, rfl, regs.after (by clear u2 q8 result; rv_keeps),
      ⟨by rv_fact, ready, slot⟩, F', now⟩)

end BtcLean.Impl.ISA.RV64.Chain
