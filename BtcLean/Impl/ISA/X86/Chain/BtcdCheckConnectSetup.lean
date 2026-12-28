import BtcLean.Impl.ISA.RV64.Chain.Go.Built
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.BtcdScriptFlags
import BtcLean.Impl.ISA.X86.Chain.CheckConnectKept
import BtcLean.Impl.ISA.X86.Chain.CheckConnectRegs
import BtcLean.Impl.ISA.X86.Chain.CheckConnectState
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The setup of the loop of btcd's checkConnectBlock on x86-64

  Behind the loading of the coins, the function gets the flags for the scripts and the
  transactions of the block.

  Checked claims:
  * `leads_checkSetup`: the function arrives at the loop over the transactions with the flags of
    the block. The maps of the deployment states are the new ones.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins ChainAt CoinMapView Fresh Given Now Pool
  SpentAt same_all same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m : Memory} {ws hs₀ hs zs ds : List (Word × Nat)} {cost depth e k n Dr : Nat}
  {i c p : Word} {bs : List Word} {b : BtcLean.Block} {l : List BlockHeader} {P : ChainParams}
  {active : Word → List BlockHeader → Prop} [Decidable (active 2#64 l)]
  [Decidable (active 3#64 l)] [Decidable (active 4#64 l)]
  {claim : (Nat → Word) → Memory → Prop} {g₀ : Flags} {fs : Word} {t : CoinTable}
  {coins : List Coin}

/-- The store of the flag word keeps the flags. -/
theorem flag_word (w : BitVec 32) :
    ((w.setWidth 64 >>> 0).setWidth 32).setWidth 64 = w.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero]
  have := w.isLt
  omega

set_option maxRecDepth 65536 in
/-- The function gets the script flags and the transactions, and it starts the loop. -/
theorem leads_checkSetup (lib : CoinRuntime G V) (states : DeploymentStates G S D (u 0) active)
    (node : ChainAt G.base S (u 3) (b.header :: l))
    (field : Shown (reads G.p) 8 (u 0 + 48#64, 8)) (field' : Within S.I (u 0 + 48#64, 8))
    (rules : RulesAt G S (S.data (u 0 + 48#64)) P) (clock : ScriptHashClock G S)
    (box : BlockBoxAt G S (u 2) b) (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40))
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] Dr cost)
    (big : 240 ≤ Dr) (deep : D.deep + 64 ≤ depth) (deep' : G.deep + 88 ≤ depth)
    (cheap : 3 * D.cost ≤ k) (q : Nat → Word) (g : Flags) (heap : Memory)
    (new : List (Word × Nat))
    (state : CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new k p bs
      b.txs.val hs₀ hs zs ds (u 6) n t coins e m heap)
    (mid : Midway G 232 u start q heap)
    (chain_ : readLE heap (u 4 + 8#64) 8 = u 0) (node_ : readLE heap (u 4 + 16#64) 8 = u 3)
    (block_ : readLE heap (u 4 + 24#64) 8 = u 2) (view_ : readLE heap (u 4 + 32#64) 8 = u 7)
    (list_ : readLE heap (u 4 + 40#64) 8 = u 6) (map : readLE heap (u 7) 8 = p)
    (hash : readLE heap (u 4 + 18446744073709551536#64) 8 = u 3 + 16#64)
    (best : readLE heap (u 4 + 18446744073709551504#64) 8 = u 7 + 8#64)
    (free : readLE heap i 4 = 0#64) (free' : readLE heap c 4 = 0#64) (holds : D.holds heap ds)
    (done : ∀ (q : Nat → Word) (g : Flags) (last : Memory) (ds' : List (Word × Nat)),
      CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new (k - 3 * D.cost) p
        bs b.txs.val hs₀ hs zs ds' (u 6) n t coins e last last →
      D.holds last ds' →
      Midway G 232 u start q last →
      CheckConnectKept u p (S.data (u 2 + 72#64)) b.txs.val.length
        (blockFlags P (ScriptHashOn b.header) active b.header l) last →
      readLE last i 4 = 0#64 → readLE last c 4 = 0#64 →
      CheckConnectRegs (S.data (u 2 + 72#64)) b.txs.val.length 0 0 0
        (blockFlags P (ScriptHashOn b.header) active b.header l) q →
      Leads G.p G.lib ⟨0x7ccb60#64, q, g, last, fs⟩
        (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x7cc9f2#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim) := by
  obtain ⟨code, now, pool, other, off, far, table, spent, fresh, same⟩ := state
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
    views⟩ := code
  delta checkConnectWrites checkConnectHolds at *
  have ready' := ready
  xgo_resume 232
  xgo_run
  have apart : ∀ s ∈ ds, Away s (hs ++ zs) := fun s inD x inH a one two =>
    off x inH s inD a two one
  refine leads_renew (rs := [(u 4 + 18446744073709551376#64 + 8#64, 16)]) (cost := 3 * D.cost) now
    other pool apart
    (leads_btcdScriptFlags (D := D) (h := b.header) (l := l) (P := P) (active := active)
      (ds := ds) flagsCode ?states ?node ?field ?field' ?rules clock ?ready other.able ?away
      ?spill ?holds) ?stores ?top ?sub ?use ?inner ?cheap ?after
  case states => exact states
  case node => exact node
  case field => exact field
  case field' => exact field'
  case rules => exact rules
  case cheap => exact cheap
  case ready =>
    refine ready_pool (qs := []) now other ?r1 ?r2 ?r3 ?r4 ?r5 ?r6 ?r7 ?r8 ?r9 ?r10 ?r11 ?r12
      ?r13 ?r14 ⟨away_nil, trivial⟩
    case r13 => exact deep
    case r14 => exact cheap
    all_goals xgo_side
  case away =>
    exact (other.less (qs := [(u 4 + 18446744073709551376#64, 8)]) (by region)).away
  case holds =>
    exact states.same holds (other.same
      (w := [(u 4 + 18446744073709551376#64, 240)]) (by region) (by region))
  case after =>
    xgo_next q₁ heap₁ ⟨renew, pool, same₁, word, nil, -, ds', holds', fresh'⟩
    obtain ⟨other, far', new'⟩ := renew ds' fresh'
    have whole := pool.join other
    have kept : readLE heap₁ (u 4 + 24#64) 8 = u 2 := by simp only [readMemory]
    xgo_run
    xgo_keep whole leads_blockTransactions (b := b) with q₂ heap₂ ⟨list_₂, count₂, -⟩
    obtain ⟨pool₂, other₂⟩ := whole.split
    have bytes₂ := bytes
    clear bytes
    xgo_run 704
    refine leads_name (fun last => Changes [(u 4 + 18446744073709551376#64, 240)] heap₂ last ∧
      CheckConnectCode G last ∧ CheckConnectKept u p (S.data (u 2 + 72#64)) b.txs.val.length
        (blockFlags P (ScriptHashOn b.header) active b.header l) last ∧
      readLE last i 4 = 0#64 ∧ readLE last c 4 = 0#64 ∧
      readLE last (u 4 + 18446744073709551608#64) 8 = u 5)
      ⟨by region, ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode,
        indexes, views⟩, ⟨?k1, ?k2, ?k3, ?k4, ?k5, ?k6, ?k7, ?k8, ?k9, ?k10, ?k11, ?k12, ?k13⟩,
        ?f1, ?f2, ?f3⟩ fun last ⟨stores, code', kept', free₂, free₂', saved⟩ => ?onward
    case onward =>
      have now' := now.stores (stores.mono (by simp))
      have pool₃ := pool₂.stores now.able (stores.mono (by simp))
      have other₃ := other₂.stores now.able (stores.mono (by simp))
      have off' : ∀ s ∈ hs ++ zs, Away s ds' := fun s one a two x hit hit' =>
        far' a two s one x hit' hit
      have moved : ∀ s ∈ hs ++ zs, Same s heap last := fun s mem =>
        same_trans (same₁ s mem) (same_trans (bytes₂ s (List.mem_append_left _ mem))
          (pool₂.same (w := [(u 4 + 18446744073709551376#64, 240)]) (by region) stores s mem))
      have holds₃ : D.holds last ds' := states.same holds' fun s mem =>
        same_trans (bytes₂ s (List.mem_append_right _ mem))
          (other₂.same (w := [(u 4 + 18446744073709551376#64, 240)]) (by region) stores s mem)
      refine done _ _ last ds' ⟨code', now', pool₃, other₃, off', far,
        table.same lib.maps fun s mem => moved s (List.mem_append_left _ mem),
        spent.same fun s mem => moved s (List.mem_append_right _ mem),
        fun s mem => Fresh.later (fresh s mem) (pool₃.held s mem) .refl, fun _ _ => ?same⟩
        holds₃ ?mid kept' free₂ free₂' ⟨?g1, ?g2, ?g3, ?g4, ?g5, ?g6, ?g7⟩
      case same => exact fun _ _ => rfl
      case mid => xgo_midway
      case g4 =>
        simp only [↓readPut]
        generalize blockFlags P (ScriptHashOn b.header) active b.header l = f
        cases f
        decide +revert +kernel
      case g5 =>
        simp only [↓readPut]
        rw [blend_read_8]
        generalize blockFlags P (ScriptHashOn b.header) active b.header l = f
        cases f
        decide +revert +kernel
      all_goals simp only [↓readPut]
    case f3 =>
      simp only [readMemory]
    all_goals simp only [readMemory]
    case k11 => exact flag_word _
    case k12 =>
      generalize blockFlags P (ScriptHashOn b.header) active b.header l = f
      cases f
      decide +revert +kernel
    case k13 =>
      generalize blockFlags P (ScriptHashOn b.header) active b.header l = f
      cases f
      decide +revert +kernel
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
