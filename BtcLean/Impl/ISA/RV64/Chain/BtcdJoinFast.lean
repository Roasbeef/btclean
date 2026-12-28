import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinSetup
import BtcLean.Impl.ISA.RV64.Chain.FastSite
import BtcLean.Impl.ISA.RV64.Chain.HashWords

/-!
  # The call of canFastAdd in btcd's checkConnectBlock on RV64

  Checked claims:
  * `leads_joinFast`: the function asks if it can skip the scripts of the block. The locks are
    free again behind the call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Go.Given} {V : CoinMapView} {D : DeploymentView} {I : IndexView}
  {u : Nat → Word} {start m₁ heap : Memory} {ws hs₀ ds₀ hs ds ks new : List (Word × Nat)}
  {cost depth k n i : Nat} {p d tip : Word} {bs : List Word} {txs : List Tx}
  {flags : Script.Flags} {h : BlockHeader} {l best : List BlockHeader}
  {f : List (BitVec 8) → Word} {T : Hash256 → List BlockHeader} {points : List (Nat × Hash256)}
  {active : Word → List BlockHeader → Prop} {seen : List BlockHeader → Prop}
  {claim : (Nat → Word) → Memory → Prop} {t : CoinTable} {q : Nat → Word}

/-- Separate ranges are separate in the other order. -/
theorem away_swap {rs ss : List (Word × Nat)} (h : ∀ r ∈ rs, Away r ss) :
    ∀ s ∈ ss, Away s rs :=
  fun s one r two x hit other => h r two s one x other hit

/-- A lock that is free in both memories is the same. -/
theorem free_same {a : Word} {m last : Memory} (one : readLE m a 4 = 0#64)
    (two : readLE last a 4 = 0#64) : Same (a, 4) m last := fun x hit => by
  have same := (read_same_iff (by decide)).mp (two.trans one.symm) (x - a).toNat hit
  have eq : a + Tokenizer.word (x - a).toNat = x := by
    rw [Tokenizer.word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel]
  rwa [eq] at same

set_option maxRecDepth 65536 in
/-- The function calls `canFastAdd` with the hash of the block. -/
theorem leads_joinFast [Decidable (FastAddable S f T h.hash tip best points)]
    (lib : CoinRuntime G V) (states : DeploymentStates G S D (u 10) seen active)
    (index : IndexLibrary G I) (blocks : BlockLibrary G)
    (site : FastSite G I S (u 10) f i T tip best points)
    (deep : G.deep + 48 + 72 ≤ depth)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551384#64, 232))
    (_args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 40))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (chain : ChainAt G S (u 11) (h :: l))
    (free : ∀ s ∈ fastLocks S (u 10), readLE m₁ s.1 4 = 0#64)
    (off_ : ∀ s ∈ fastLocks S (u 10), Away s ks)
    (state : RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ ds₀ hs
      ds (fastLocks S (u 10) ++ ks) t n m₁ heap)
    (kept : JoinKept u p heap) (setup : JoinSetup u d txs.length flags heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread) (at10 : q 10 = u 10)
    (done : ∀ q last,
      RuleState G S V D ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ ds₀ hs ds
        (fastLocks S (u 10) ++ ks) t n m₁ last →
      JoinKept u p last → JoinSetup u d txs.length flags last →
      q 2 = u 2 + 18446744073709551384#64 → q 27 = G.thread →
      q 10 = (if FastAddable S f T h.hash tip best points then 1#64 else 0#64) →
      Leads G.p G.lib ⟨0x2fc456#64, q, last⟩
        (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x2fc450#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨node_, up, skip, work⟩ := id chain
  have key := node_.hash
  have own_ := node_.own
  have shown_ := node_.shown
  obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
    flagsCode, indexes, views⟩, now, pool, dpool, others, far, off, coins, holds, same, fresh,
    dfresh⟩ := state
  obtain ⟨locks, others⟩ := others.split
  have hashOwn : Within S.I (u 11 + 16#64, 32) := own_.part (by region)
  have here₁ : (S.data (u 10 + 160#64) + 40#64, 4) ∈ fastLocks S (u 10) := .head _
  have here₂ : (S.data (u 10 + 176#64), 4) ∈ fastLocks S (u 10) := .tail _ (.head _)
  have same₁ : Same (S.data (u 10 + 160#64) + 40#64, 4) m₁ heap :=
    same _ (List.mem_append_left _ here₁)
  have same₂ : Same (S.data (u 10 + 176#64), 4) m₁ heap := same _ (List.mem_append_left _ here₂)
  have free₁ := free _ here₁
  have free₂ := free _ here₂
  have one : readLE heap (S.data (u 10 + 160#64) + 40#64) 4 = 0#64 := by
    rw [same₁.read (n := 4) (by region), free₁]
  have two : readLE heap (S.data (u 10 + 176#64)) 4 = 0#64 := by
    rw [same₂.read (n := 4) (by region), free₂]
  have rest := ((pool.join (dpool.join others)).more (qs := fastLocks S (u 10))
    fun s mem => (List.mem_append.mp mem).elim
      (fun mem x one => far s mem x (List.mem_append_left _ one))
      fun mem => (List.mem_append.mp mem).elim
        (fun mem x one => off s mem x (List.mem_append_right _ (List.mem_append_left _ one)))
        (away_swap off_ s)).input hashOwn
  have wide := (now.with_pool locks).input hashOwn
  have clear₄ := locks.away _ here₁
  have clear₅ := locks.away _ here₂
  have back_ := now.world.still
  clear now
  obtain ⟨back, chain_, node, block, view_, none, best_, hash, map⟩ := kept
  obtain ⟨data, size, word, hashes, witness⟩ := setup
  have locks_ := locks
  have after : Covered (joinHolds (u 2) (u 13) ++ fastLocks S (u 10))
      ((u 11 + 16#64, 32) :: (joinHolds (u 2) (u 13) ++ fastLocks S (u 10))) :=
    fun s mem => ⟨s, .tail _ mem, .refl⟩
  have fewer : Covered (joinHolds (u 2) (u 13))
      ((u 11 + 16#64, 32) :: (joinHolds (u 2) (u 13) ++ fastLocks S (u 10))) :=
    fun s mem => ⟨s, .tail _ (List.mem_append_left _ mem), .refl⟩
  obtain ⟨clear, clear', clear'', -⟩ := away
  have still := back_
  have skirts := wide.skirts
  have apart := site.apart
  simp only [joinWrites, joinHolds, fastLocks, List.cons_append, List.nil_append] at wide rest
  simp only [joinWrites, joinHolds, fastLocks, List.cons_append, List.nil_append] at clear₄ skirts
  simp only [joinHolds, List.cons_append, List.nil_append] at clear clear' clear'' clear₅
  go_run
  go_keep rest (leads_btcdCanFastAdd (H := h.hash) (t := tip) (best := best) (points := points)
    (T := T) (f := f) (n := i) index blocks flagsCode indexes views jumps) with v last
    ⟨yes, no, one', two'⟩
  case call.at_ => exact key.bytes still
  case next =>
    have small : Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551384#64) depth
        (joinWrites (u 2) (u 13) ++ fastLocks S (u 10))
        (joinHolds (u 2) (u 13) ++ fastLocks S (u 10)) new k last :=
      now.less (fun s mem => ⟨s, mem, .refl⟩) after (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl
    have locks' := small.pool locks_.away
    have now' := small.drop_pool
    clear now
    have whole := rest.less fewer
    obtain ⟨pool, tail_⟩ := whole.split
    obtain ⟨dpool, others⟩ := tail_.split
    have still₁ : Same (S.data (u 10 + 160#64) + 40#64, 4) heap last := free_same one one'
    have still₂ : Same (S.data (u 10 + 176#64), 4) heap last := free_same two two'
    replace same : ∀ s ∈ fastLocks S (u 10) ++ ks, Same s m₁ last := same_all same fun s mem =>
      (List.mem_append.mp mem).elim
        (fun mem => by
          obtain _ | ⟨_, _ | ⟨_, no⟩⟩ := mem
          · exact still₁
          · exact still₂
          · exact absurd no List.not_mem_nil)
        fun mem => bytes s (List.mem_append_right _ (List.mem_append_right _ mem))
    replace coins := coins.same lib.maps fun s mem => bytes s (List.mem_append_left _ mem)
    replace holds := states.same holds fun s mem =>
      bytes s (List.mem_append_right _ (List.mem_append_left _ mem))
    replace fresh := fun s mem => (pool.fresh start s mem).trace fresh
    replace dfresh := fun s mem => (dpool.fresh start s mem).trace dfresh
    refine done v last ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩,
      header⟩, flagsCode, indexes, views⟩, now', pool, dpool, locks'.join others, far, off, coins,
      holds, same, fresh, dfresh⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ⟨?_, ?_, ?_, ?_, ?_⟩ (by assumption) (by assumption) ?_
    all_goals try simp only [readMemory]
    split
    · exact yes ‹_›
    · exact no ‹_›
  · exact site.field
  · exact site.field'
  · exact site.head
  · exact site.head'
  · exact site.index
  · exact site.tree
  · exact site.view
  · exact site.checkpoints
  · exact site.lock
  · exact site.lock'

end BtcLean.Impl.ISA.RV64.Chain
