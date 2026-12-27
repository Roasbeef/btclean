import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.X86.Chain.BtcdCheckpoints
import BtcLean.Impl.ISA.X86.Chain.BtcdContextErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdNetwork
import BtcLean.Impl.ISA.RV64.Chain.ContextVerdict
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The checkpoints in CheckBlockHeaderContext in btcd on x86-64

  After the consensus rules the function hashes the header and asks the chain
  about its checkpoints.

  Checked claims:
  * `leads_askCheckpoints`: the end of the function returns the decision of
    `ContextVerdict` for a header that meets the rules.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (copy_words Given Now count_lt flagWord)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {f g : Flags} {fs : Word}
  {cost : Nat} {w₁ w₂ : Word} {P : HeaderChainParams} {fast skip : Bool} {ctx : HeaderContext}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

set_option maxRecDepth 65536 in
/-- The rest of the function after the rules. -/
theorem leads_askCheckpoints (rt : Runtime G) (hashes : HashLibrary G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (points : Linked G.p BtcdCheckpointAMD64.image heap)
    (types : BtcdTypes S) (tables : BtcdTables G S) (head : HeaderAt G S (r 0) h)
    (checks : Checkpoints G S (r 8) w₁ w₂ good last)
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] [] (G.deep + 496 + 320) cost)
    (mid : Midway G 312 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 56), (r 8 + 240#64, 16)], cost, m⟩
      (r 4 + 18446744073709551296#64) (G.deep + 496)
      [(r 4 + 18446744073709551296#64, 320), (r 8 + 240#64, 16)]
      [(r 4 + 18446744073709551296#64, 320), (r 4 + 8#64, 56), (r 8 + 240#64, 16), (r 4, 8)] []
      (14 * G.fee) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (slot : readLE heap (r 4 + 8#64) 8 = r 0) (slot₁ : readLE heap (r 4 + 40#64) 8 = chainTable)
    (slot₂ : readLE heap (r 4 + 48#64) 8 = r 8)
    (slot₃ : readLE heap (r 4 + 56#64) 1 = flagWord skip)
    (slot₄ : readLE heap (r 4 + 18446744073709551432#64) 4 = BitVec.ofNat 64 ctx.height)
    (low : ctx.height < 2 ^ 31)
    (apart : Apart (r 8 + 240#64, 16) (r 4 + 18446744073709551296#64, 320))
    (word : readLE heap (r 8 + 240#64) 8 = w₁) (word' : readLE heap (r 8 + 248#64) 8 = w₂)
    (fine : ruleCode P fast ctx = none) :
    Leads G.p G.lib ⟨0x7c3a68#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] cost
        fun q heap => ∃ e, ContextVerdict P fast skip ctx (good ctx.height h.hash) last e ∧
          RuleVerdict G m heap q e) := by
  have flag := rt.flag
  have own : Within S.I (0xa0a820#64, 48) := types.hash.own
  have size : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₁ : Shown (reads G.p) 8 (0xb06c30#64, 72) := tables.chain.shown
  have own₁ : Within S.I (0xb06c30#64, 72) := tables.chain.constant.own
  have verify : readLE S.start 0xb06c70#64 8 = 0x7c5f40#64 :=
    tables.chain.constant.read 64 8 0x7c5f40 (by decide)
  have find : readLE S.start 0xb06c58#64 8 = 0x7c5f80#64 :=
    tables.chain.constant.read 40 8 0x7c5f80 (by decide)
  have shown₂ : Shown (reads G.p) 8 (0xb04ee0#64, 64) := tables.blockNode.shown
  have own₂ : Within S.I (0xb04ee0#64, 64) := tables.blockNode.constant.own
  have nodeHeight : readLE S.start 0xb04f00#64 8 = 0x7a2700#64 :=
    tables.blockNode.constant.read 32 8 0x7a2700 (by decide)
  xgo_resume 312
  cases skip with
  | true =>
    rw [flagWord, ite_eq_left rfl] at slot₃
    xgo_run
    xgo_return
    exact ⟨_, .skip fine rfl, .pass rfl rfl⟩
  | false =>
    rw [flagWord, ite_eq_right Bool.false_ne_true] at slot₃
    xgo_run
    xgo_call rt.newObject _ _ _ _ _ 32 8 with q₁ heap ⟨fresh, obj, zeros⟩
    generalize at_ : q₁ 0 = d at *
    xgo_run
    xgo_call hashes.headerHash _ _ _ _ _ h with q₂ heap hash
    xgo_run 819
    refine leads_have (fun heap => Symbolic.Bytes heap (r 4 + 18446744073709551396#64) h.hash.bytes)
      (fun i lt => (copy_words (n := 4) (fun k less => ?_) i (by simpa using lt)).trans
        (hash i lt)) fun hash => ?_
    · clear * - less
      interval_cases k <;> simp only [Nat.mul_zero, Nat.reduceMul, readMemory, BitVec.add_zero,
        BitVec.add_assoc, addLiterals]
    xgo_run 842
    refine leads_have (fun heap => Symbolic.Bytes heap (r 4 + 18446744073709551364#64) h.hash.bytes)
      (fun i lt => (copy_words (n := 4) (fun k less => ?_) i (by simpa using lt)).trans
        (hash i lt)) fun hash => ?_
    · clear * - less
      interval_cases k <;> simp only [Nat.mul_zero, Nat.reduceMul, readMemory, BitVec.add_zero,
        BitVec.add_assoc, addLiterals]
    xgo_run 868
    refine leads_have (fun heap => Symbolic.Bytes heap d h.hash.bytes)
      (fun i lt => (copy_words (n := 4) (fun k less => ?_) i (by simpa using lt)).trans
        (hash i lt)) fun hash => ?_
    · clear * - less
      interval_cases k <;> simp only [Nat.mul_zero, Nat.reduceMul, readMemory, BitVec.add_zero,
        BitVec.add_assoc, addLiterals]
    xgo_run
    simp only [narrow_ofNat, wide_small (show ctx.height < 2 ^ 32 by omega)]
    xgo_call checks.verify _ _ _ _ ctx.height h.hash points with q₃ heap ok
    · exact hash.same (n := 32) (by simp) (by region)
    cases same : good ctx.height h.hash with
    | false =>
      rw [same, ite_eq_right Bool.false_ne_true] at ok
      xgo_run
      rw [ite_eq_left ok]
      refine (leads_badCheckpoint (m := m) (cost := cost) rt code types ready ?_
        ?_).mono fun t back => { back with out := ⟨_, .mismatch fine rfl rfl, back.out⟩ }
      · xgo_midway
      · go_state
      all_goals simp only [↓readPut, readMemory]
    | true =>
      rw [same, ite_eq_left rfl] at ok
      xgo_run
      rw [ite_eq_right (by rw [ok]; decide)]
      xgo_run
      xgo_call checks.find _ _ _ _ points with q₄ heap ⟨clean, c, reached, found⟩
      cases c with
      | none =>
        change q₄ 0 = 0#64 at found
        xgo_run
        xgo_return
        exact ⟨_, by simpa using ContextVerdict.fork none fine rfl rfl reached, .pass rfl rfl⟩
      | some n =>
        obtain ⟨kind, h', node⟩ := found
        have shown₃ : Shown (reads G.p) _ _ := node.shown
        have own₃ := node.own
        have height := node.height
        have low' := node.low
        xgo_run
        xgo_run
        xgo_run
        simp only [narrow_ofNat, toInt_small32 (show n < 2 ^ 31 by omega), toInt_small32 low]
        have verdict := ContextVerdict.fork (skip := false) (good := true) (some n) fine rfl rfl
          reached
        by_cases less : ctx.height < n
        · rw [ite_eq_left ⟨n, rfl, less⟩] at verdict
          rw [ite_eq_left (Int.ofNat_lt.mpr less)]
          refine (leads_oldFork (m := m) (cost := cost) rt code types tables node ready
            ?_ ?_ ?_ ?_).mono fun t back =>
              { back with out := ⟨_, verdict, back.out⟩ }
          · xgo_midway
          · go_state
          all_goals simp only [↓readPut, readMemory]
        · rw [ite_eq_right fun ⟨k, mem, less'⟩ => less (Option.some.inj mem ▸ less')] at verdict
          rw [ite_eq_right fun less' => less (Int.ofNat_lt.mp less')]
          xgo_run
          xgo_return
          exact ⟨_, verdict, .pass rfl rfl⟩

end BtcLean.Impl.ISA.X86.Chain
