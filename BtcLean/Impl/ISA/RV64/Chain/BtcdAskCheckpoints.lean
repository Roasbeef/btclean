import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckpoints
import BtcLean.Impl.ISA.RV64.Chain.BtcdContextErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdNetwork
import BtcLean.Impl.ISA.RV64.Chain.ContextVerdict
import BtcLean.Impl.ISA.RV64.Chain.Go.HashLibrary

/-!
  # The checkpoints in CheckBlockHeaderContext in btcd on RV64

  After the consensus rules the function hashes the header and asks the chain
  about its checkpoints.

  Checked claims:
  * `leads_askCheckpoints`: the end of the function returns the decision of
    `ContextVerdict` for a header that meets the rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {cost : Nat} {w₁ w₂ : Word} {P : HeaderChainParams} {fast skip : Bool} {ctx : HeaderContext}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

set_option maxRecDepth 65536 in
/-- The rest of the function after the rules. -/
theorem leads_askCheckpoints (rt : Runtime G) (hashes : HashLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdHeaderRV64.image heap)
    (parts : Linked G.p ContextPart.image heap)
    (points : Linked G.p BtcdCheckpointRV64.image heap)
    (types : BtcdTypes S) (tables : BtcdTables G S) (head : HeaderAt G S (r 10) h)
    (checks : Checkpoints G S (r 15) w₁ w₂ good last)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 56), (r 15 + 240#64, 16)], cost, m⟩
      (r 2 + 18446744073709551304#64) (G.deep + 496)
      [(r 2 + 18446744073709551304#64, 312), (r 15 + 240#64, 16)]
      [(r 2 + 18446744073709551304#64, 312), (r 2 + 8#64, 56), (r 15 + 240#64, 16)] []
      (14 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551304#64, 312))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (link : (r 1).toNat % 2 = 0) (thread' : r 27 = G.thread)
    (top : q 2 = r 2 + 18446744073709551304#64) (thread : q 27 = G.thread)
    (back : readLE heap (r 2 + 18446744073709551304#64) 8 = r 1)
    (slot : readLE heap (r 2 + 8#64) 8 = r 10) (slot₁ : readLE heap (r 2 + 40#64) 8 = chainTable)
    (slot₂ : readLE heap (r 2 + 48#64) 8 = r 15)
    (slot₃ : readLE heap (r 2 + 56#64) 1 = flagWord skip)
    (slot₄ : readLE heap (r 2 + 18446744073709551440#64) 4 = BitVec.ofNat 64 ctx.height)
    (low : ctx.height < 2 ^ 31)
    (apart : Apart (r 15 + 240#64, 16) (r 2 + 18446744073709551304#64, 312))
    (word : readLE heap (r 15 + 240#64) 8 = w₁) (word' : readLE heap (r 15 + 248#64) 8 = w₂)
    (fine : ruleCode P fast ctx = none) :
    Leads G.p G.lib ⟨0x2faee8#64, q, heap⟩
      (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)] cost
        fun q heap => ∃ e, ContextVerdict P fast skip ctx (good ctx.height h.hash) last e ∧
          RuleVerdict G m heap q e) := by
  have flag := rt.flag
  have own : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₁ : Shown G.p.readable 8 (0x5ee548#64, 72) := tables.chain.shown
  have own₁ : Within S.I (0x5ee548#64, 72) := tables.chain.constant.own
  have verify : readLE S.start 0x5ee588#64 8 = 0x2fc9d0#64 :=
    tables.chain.constant.read 64 8 0x2fc9d0 (by decide)
  have find : readLE S.start 0x5ee570#64 8 = 0x2fca00#64 :=
    tables.chain.constant.read 40 8 0x2fca00 (by decide)
  have shown₂ : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
  have own₂ : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
  have nodeHeight : readLE S.start 0x5edb48#64 8 = 0x2dd1f8#64 :=
    tables.blockNode.constant.read 32 8 0x2dd1f8 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  cases skip with
  | true =>
    rw [flagWord, ite_eq_left rfl] at slot₃
    go_run
    go_run
    go_return
    exact ⟨_, .skip fine rfl, .pass rfl rfl⟩
  | false =>
    rw [flagWord, ite_eq_right Bool.false_ne_true] at slot₃
    go_run
    go_call rt.newObject _ _ _ 32 8 with q₁ heap ⟨fresh, obj, zeros⟩
    generalize at_ : q₁ 10 = d at *
    go_run
    go_call hashes.headerHash _ _ _ h with q₂ heap hash
    · simp only [readMemory]
      decide
    · simpa only [readMemory] using head
    go_run 52
    go_copy heap
    replace hash : Symbolic.Bytes heap (r 2 + 18446744073709551404#64) h.hash.bytes :=
      fun i lt => (copy i (by simpa using lt)).trans (hash i lt)
    clear copy
    go_run 134
    go_copy heap
    replace hash : Symbolic.Bytes heap (r 2 + 18446744073709551372#64) h.hash.bytes :=
      fun i lt => (copy i (by simpa using lt)).trans (hash i lt)
    clear copy
    go_run 216
    go_copy heap
    replace hash : Symbolic.Bytes heap d h.hash.bytes :=
      fun i lt => (copy i (by simpa using lt)).trans (hash i lt)
    clear copy
    go_run
    rw [height_signed low]
    go_call checks.verify _ _ ctx.height h.hash points with q₃ heap ok
    cases same : good ctx.height h.hash with
    | false =>
      rw [same, flagWord, ite_eq_right Bool.false_ne_true] at ok
      go_run
      refine (leads_badCheckpoint (m := m) (cost := cost) rt jumps parts types ?_ frame link thread'
        ?_ ?_ ?_).mono fun t back => { back with out := ⟨_, .mismatch fine rfl rfl, back.out⟩ }
      · go_state
      all_goals simp only [↓readPut, readMemory]
    | true =>
      rw [same, flagWord, ite_eq_left rfl] at ok
      go_run
      go_call checks.find _ _ points with q₄ heap ⟨clean, c, reached, found⟩
      · simp only [readMemory]
      · simp only [readMemory]
      cases c with
      | none =>
        change q₄ 10 = 0#64 at found
        go_run
        go_return
        exact ⟨_, by simpa using ContextVerdict.fork none fine rfl rfl reached, .pass rfl rfl⟩
      | some n =>
        obtain ⟨kind, h', node⟩ := found
        have shown₃ := node.shown
        have own₃ := node.own
        have height := node.height
        have low' := node.low
        go_run
        go_run
        rw [height_signed (by omega : n < 2 ^ 31), height_signed low]
        have verdict := ContextVerdict.fork (skip := false) (good := true) (some n) fine rfl rfl
          reached
        by_cases less : ctx.height < n
        · rw [ite_eq_left ⟨n, rfl, less⟩] at verdict
          rw [ite_eq_left ((count_lt (by omega) (by omega)).mpr less)]
          refine (leads_oldFork (m := m) (cost := cost) rt jumps code parts types tables node ?_
            frame link thread' ?_ ?_ ?_ ?_ ?_).mono fun t back =>
              { back with out := ⟨_, verdict, back.out⟩ }
          · go_state
          all_goals simp only [↓readPut, readMemory]
        · rw [ite_eq_right fun ⟨k, mem, less'⟩ => less (Option.some.inj mem ▸ less')] at verdict
          rw [ite_eq_right fun less' => less ((count_lt (by omega) (by omega)).mp less')]
          go_run
          go_return
          exact ⟨_, verdict, .pass rfl rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
