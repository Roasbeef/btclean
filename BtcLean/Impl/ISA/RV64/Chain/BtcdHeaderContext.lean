import BtcLean.Impl.ISA.RV64.Chain.BtcdAskCheckpoints
import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckPow
import BtcLean.Impl.ISA.RV64.Chain.BtcdContextVersion
import BtcLean.Impl.ISA.RV64.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.RV64.Chain.BtcdNextDifficulty
import BtcLean.Impl.ISA.RV64.Chain.BtcdTimeWarp

/-!
  # CheckBlockHeaderContext in btcd on RV64

  The function compares a header with the blocks before it. It checks the target,
  the median time, the rule against time warps, the version and the checkpoints
  of the chain.

  Checked claims:
  * `leads_headerContext`: the function returns a verdict that `ContextVerdict`
    allows. By `contextVerdict_iff` it returns no error exactly for the headers
    that meet the rules of the consensus model and that no checkpoint forbids.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory}
  {cost : Nat} {w₁ w₂ t o f : Word} {P : HeaderChainParams} {fast skip : Bool}
  {ctx : HeaderContext} {h h' : BlockHeader} {l : List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

private theorem half_word {n : Nat} (small : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n >>> 0)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem byte_flag (b : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (flagWord b >>> 0)) = flagWord b := by
  cases b <;> rfl

private theorem compact_word (x : Word) :
    x <<< 32 >>> 32 = BitVec.ofNat 64 (bitsOf x).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [bitsOf, UInt32.toNat_ofBitVec, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The rest of the function from the version rule on. -/
private theorem leads_askVersion (rt : Runtime G) (hashes : HashLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image heap) (code : Linked G.p BtcdHeaderRV64.image heap)
    (parts : Linked G.p ContextPart.image heap)
    (points : Linked G.p BtcdCheckpointRV64.image heap)
    (types : BtcdTypes S) (tables : BtcdTables G S) (head : HeaderAt G S (r 10) ctx.header)
    (checks : Checkpoints G S (r 15) w₁ w₂ good last)
    (table : ParamsAt G S (q 10) P.pow) (versions : VersionsAt S (q 10) P.version)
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
    (level : q 5 = BitVec.ofNat 64 ctx.height) (low : ctx.height < 2 ^ 31)
    (apart : Apart (r 15 + 240#64, 16) (r 2 + 18446744073709551304#64, 312))
    (word : readLE heap (r 15 + 240#64) 8 = w₁) (word' : readLE heap (r 15 + 248#64) 8 = w₂)
    (fine : ruleCode P fast ctx =
      if P.version.versionRule.check ctx = false then some 3 else none) :
    Leads G.p G.lib ⟨0x2fae58#64, q, heap⟩
      (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)] cost
        fun q heap => ∃ e, ContextVerdict P fast skip ctx (good ctx.height ctx.header.hash) last e ∧
          RuleVerdict G m heap q e) := by
  have rule : P.version.versionRule.check ctx = true ↔ ¬OldVersion P.version ctx :=
    (P.version.versionRule.check_iff ctx).trans (P.version.versionRule_holds_iff ctx)
  refine leads_versionRule (a := r 10) (ctx := ctx) parts head table versions now ?_ ?_ level low
    (fun u top' thread₁ new => ?_) fun u top' thread₁ one old => ?_
  · rw [top]
    simp only [BitVec.add_assoc, addLiterals]
    region
  · simp only [top, BitVec.add_assoc, addLiterals, slot]
  · rw [ite_eq_right (by rw [rule.mpr new]; decide)] at fine
    exact leads_askCheckpoints rt hashes jumps code parts points types tables head checks now frame
      spill link thread' (top'.trans top) (thread₁.trans thread) back slot slot₁ slot₂ slot₃ slot₄
      low apart word word' fine
  · rw [ite_eq_left (Bool.eq_false_iff.mpr fun new => rule.mp new old)] at fine
    refine (leads_oldVersion (m := m) (cost := cost) rt jumps parts types head ?_ frame link thread'
      (top'.trans top) (thread₁.trans thread) back one).mono
        fun t back => { back with out := ⟨_, .rule 3 fine, back.out⟩ }
    go_state

set_option maxRecDepth 65536 in
/-- CheckBlockHeaderContext gets a header, the block before it, the flags, the
chain and a flag that skips the checkpoints. Bit 0 of the flags skips the rules
about the target and the time. -/
theorem leads_headerContext (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (work : Linked G.p BtcdWorkRV64.image m)
    (code : Linked G.p BtcdHeaderRV64.image m) (context : Linked G.p BtcdContextRV64.image m)
    (points : Linked G.p BtcdCheckpointRV64.image m) (time : Linked G.p BtcdTimeRV64.image m)
    (types : BtcdTypes S) (logs : LogTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (logger : Logger G S 0xa87720#64 t o f)
    (ready : Ready G S r m [(r 2 + 8#64, 56), (r 15 + 240#64, 16)] [] (G.deep + 496 + 312)
      (50 * G.fee + 1264))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 56))
    (head : HeaderAt G S (r 10) h) (chain : CtxAt G S (r 11) (r 12) (h' :: l))
    (flags : r 13 &&& 1#64 = flagWord fast) (at_ : r 14 = chainTable)
    (net : NetworkAt G S (r 15) P.pow)
    (versions : VersionsAt S (readLE S.start (r 15 + 48#64) 8) P.version)
    (checks : Checkpoints G S (r 15) w₁ w₂ good last) (flag' : r 16 = flagWord skip)
    (word : readLE m (r 15 + 240#64) 8 = w₁) (word' : readLE m (r 15 + 248#64) 8 = w₂)
    (some : 0 < P.pow.powLimit) (bounds : P.pow.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h' :: l, (P.pow.deriveTarget x.bits).isSome)
    (fixed : P.pow.noRetargeting = true → ∀ x ∈ h' :: l, x.bits = P.pow.powLimitCompact) :
    Leads G.p G.lib ⟨btcdRV64HeaderContextBase, r, m⟩
      (Returned G ⟨btcdRV64HeaderContextBase, r, m⟩ [(r 2 + 8#64, 56), (r 15 + 240#64, 16)]
        (50 * G.fee + 1264) fun q heap =>
          ∃ e, ContextVerdict P fast skip (.onTop (h' :: l) h)
            (good (l.length + 1) h.hash) last e ∧ RuleVerdict G m heap q e) := by
  have parts := context_parts code
  have shown : Shown G.p.readable 8 (0x5edb28#64, 64) := tables.blockNode.shown
  have own : Within S.I (0x5edb28#64, 64) := tables.blockNode.constant.own
  have nodeHeight : readLE S.start 0x5edb48#64 8 = 0x2dd1f8#64 :=
    tables.blockNode.constant.read 32 8 0x2dd1f8 (by decide)
  have nodeTime : readLE S.start 0x5edb60#64 8 = 0x2dd218#64 :=
    tables.blockNode.constant.read 56 8 0x2dd218 (by decide)
  have shown₂ : Shown G.p.readable 8 (0x5ee548#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0x5ee548#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0x5ee560#64 8 = 0x2fc9a0#64 :=
    tables.chain.constant.read 24 8 0x2fc9a0 (by decide)
  have params : readLE S.start 0x5ee568#64 8 = 0x2fc990#64 :=
    tables.chain.constant.read 32 8 0x2fc990 (by decide)
  have shown₃ := globals.zone_shown
  have own₃ := globals.zone_own
  have local_ := globals.zone
  have shown₁ := net.shown
  have own₁ := net.own
  have field₁ := net.field
  have blocks := net.interval
  have one := net.some
  have few := net.few
  have table := net.params
  generalize ptr : readLE S.start (r 15 + 48#64) 8 = a at table versions
  have shown₄ := table.shown
  have own₄ := table.own
  have warp := table.first
  obtain ⟨list, eq⟩ := chain
  rw [ite_eq_right (by cases ·)] at eq
  have shown₅ := list.1.shown
  have own₅ := list.1.own
  have height := list.1.height
  have stamp := list.1.time
  have low := list.1.low
  have shown₆ := head.shown
  have own₆ := head.own
  have bits := head.bits
  have nanos := head.nanos
  have seconds := head.time
  go_start 312
  go_run
  go_run
  go_run
  rw [height_signed (by omega : l.length < 2 ^ 31),
    show BitVec.ofNat 64 l.length + 1#64 = BitVec.ofNat 64 (l.length + 1) from
      (BitVec.ofNat_add ..).symm] at jumps work code context points time parts ⊢
  rw [flag_and (c := 1) _ (by decide), flags]
  cases fast with
  | true =>
    rw [flagWord, ite_eq_left rfl, ite_eq_right (by decide)]
    refine leads_askVersion (m := m) (cost := 50 * G.fee + 1264) (fast := true)
      (ctx := .onTop (h' :: l) h) rt hashes jumps code parts points
      types tables head checks ?_ ?_ ?_ frame spill link thread ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ low ?_
      ?_ ?_ ?_
    · exact table
    · exact versions
    · go_state
    all_goals try simp only [↓readPut, readMemory]
    · exact byte_flag skip
    · exact half_word low
    · rfl
    · region
    · exact ruleCode_fast
  | false =>
    rw [flagWord, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
    go_run
    go_call leads_nextDifficulty (time := h.time) rt big math jumps work code context tables logs
      types logger with q₁ heap ⟨next, clean, -⟩
    · exact ⟨list, (ite_eq_right (by cases ·)).symm⟩
    have target : P.requiredBits (.onTop (h' :: l) h) = bitsOf (q₁ 10) := by
      change (P.pow.getNextWorkRequired l.length (h' :: l) h.time).getD _ = _
      rw [next]
      rfl
    have large : h.time.toNat < 2 ^ 32 := h.time.toNat_lt
    have large' : h'.time.toNat < 2 ^ 32 := h'.time.toNat_lt
    have middle : medianTimePast (h' :: l) < 2 ^ 32 := by
      obtain ⟨x, -, eq⟩ := medianTimePast_mem (previous := h' :: l) (by simp)
      exact eq ▸ x.time.toNat_lt
    go_run
    rw [compact_word]
    refine leads_branch (fun same => ?_) fun other => ?_
    · have rule₁ : (HeaderContext.bitsRule P.requiredBits).Holds (.onTop (h' :: l) h) := by
        change h.bits = P.requiredBits (.onTop (h' :: l) h)
        rw [target, ← bitsOf_ofNat h.bits, same, bitsOf_ofNat]
      go_run
      go_call leads_medianTime (h := h') (l := l) rt sort jumps code types tables globals with
        q₂ heap ⟨wall, ext, loc⟩
      · exact ⟨list, (ite_eq_right (by cases ·)).symm⟩
      go_run
      go_call leads_timeAfter time with q₃ heap late
      rw [stamp_toInt (by omega), stamp_toInt (by omega)] at late
      by_cases after : medianTimePast (h' :: l) < h.time.toNat
      · have rule₂ : HeaderContext.timeAfterMedianRule.Holds (.onTop (h' :: l) h) := after
        rw [ite_eq_left (by omega)] at late
        cases new : P.pow.enforceBip94 with
        | false =>
          have fine := ruleCode_version (P := P) rule₁ rule₂
            (HeaderContext.timewarpRule_holds_of_not_bip94 new _)
          rw [new, flagWord, ite_eq_right Bool.false_ne_true] at warp
          go_run
          go_run
          go_run 6
          refine leads_askVersion (m := m) (cost := 50 * G.fee + 1264) (fast := false)
            (ctx := .onTop (h' :: l) h) rt hashes jumps code parts points
            types tables head checks ?_ ?_ ?_ frame spill link thread ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ low
            ?_ ?_ ?_ fine
          · exact table
          · exact versions
          · go_state
          all_goals try simp only [↓readPut, readMemory]
          · exact byte_flag skip
          · exact half_word low
          · exact height_signed low
          · region
        | true =>
          rw [new, flagWord, ite_eq_left rfl] at warp
          go_run
          go_run
          go_run
          go_run
          rw [height_signed few] at jumps work code context points time parts ⊢
          rw [height_signed low, show BitVec.ofNat 64 h'.time.toNat + 62135596800#64 =
            BitVec.ofNat 64 (h'.time.toNat + epoch) from (BitVec.ofNat_add ..).symm]
          go_call leads_noTimeWarp (n := l.length + 1) (k := P.pow.interval) (t := h.time.toNat)
            (t' := h'.time.toNat) rt jumps code time types tables with q₄ heap
            ⟨type, fresh, error, broken, nil⟩
          · exact head.zone
          by_cases early : (l.length + 1) % P.pow.interval = 0 ∧ h.time.toNat + 600 < h'.time.toNat
          · have broken' : ruleCode P false (.onTop (h' :: l) h) = .some 43 :=
              ruleCode_warp rule₁ rule₂ fun rule => absurd
                ((HeaderContext.timewarpRule_holds_iff new _).mp rule early.1 h' rfl)
                (not_le.mpr early.2)
            rw [ite_eq_left early] at type fresh error broken now skirts
            simp only [errorSize, reduceCtorEq, ite_false] at type fresh error now skirts
            go_run
            go_run
            go_return
            exact ⟨_, .rule 43 broken', .fail type (made _ (.head _)) error (broken 43 rfl)⟩
          · have fine := ruleCode_version (P := P) rule₁ rule₂
              ((HeaderContext.timewarpRule_holds_iff new (.onTop (h' :: l) h)).mpr
                fun first x mem => by
                  cases mem
                  exact not_lt.mp fun late => early ⟨first, late⟩)
            rw [ite_eq_right early] at type fresh error nil now skirts
            simp only [ite_true] at type
            clear fresh error broken nil
            go_run
            go_run 6
            refine leads_askVersion (m := m) (cost := 50 * G.fee + 1264) (fast := false)
              (ctx := .onTop (h' :: l) h) rt hashes jumps code parts points
              types tables head checks ?_ ?_ ?_ frame spill link thread ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              low ?_ ?_ ?_ fine
            · exact table
            · exact versions
            · go_state
            all_goals try simp only [↓readPut, readMemory]
            · exact byte_flag skip
            · exact half_word low
            · exact height_signed low
            · region
      · have broken := ruleCode_time (P := P) rule₁ after
        rw [ite_eq_right (by omega)] at late
        go_run
        replace now := now.input own₆
        refine (leads_oldTime (m := m) (cost := 50 * G.fee + 1264) rt jumps parts types head ?_
          frame spill link thread ?_ ?_ ?_ ?_ ?_).mono
            fun t back => { back with out := ⟨_, .rule 5 broken, back.out⟩ }
        · go_state
        all_goals simp only [↓readPut, readMemory]
    have broken : ruleCode P false (.onTop (h' :: l) h) = .some 8 := ruleCode_bits fun same => by
      change h.bits = P.requiredBits (.onTop (h' :: l) h) at same
      exact other (by rw [← target, ← same])
    refine (leads_wrongBits (m := m) (cost := 50 * G.fee + 1264) rt jumps parts types ?_ frame link
      thread ?_ ?_ ?_).mono fun t back => { back with out := ⟨_, .rule 8 broken, back.out⟩ }
    · go_state
    all_goals simp only [↓readPut, readMemory]

end BtcLean.Impl.ISA.RV64.Chain
