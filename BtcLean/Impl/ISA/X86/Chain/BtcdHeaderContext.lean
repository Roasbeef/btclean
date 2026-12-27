import BtcLean.Impl.ISA.X86.Chain.BtcdAskCheckpoints
import BtcLean.Impl.ISA.X86.Chain.BtcdCheckPow
import BtcLean.Impl.ISA.X86.Chain.BtcdContextVersion
import BtcLean.Impl.ISA.X86.Chain.BtcdMedianTime
import BtcLean.Impl.ISA.X86.Chain.BtcdNextDifficulty
import BtcLean.Impl.ISA.X86.Chain.BtcdTimeWarp

/-!
  # CheckBlockHeaderContext in btcd on x86-64

  The function compares a header with the blocks before it. It checks the target,
  the median time, the rule against time warps, the version and the checkpoints
  of the chain.

  Checked claims:
  * `leads_headerContext`: the function returns a verdict that `ContextVerdict`
    allows. By `contextVerdict_iff` it returns no error exactly for the headers
    that meet the rules of the consensus model and that no checkpoint forbids.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given NetworkAt Now ParamsAt VersionsAt epoch errorSize flagWord)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory}
  {f g : Flags} {fs : Word}
  {cost : Nat} {w₁ w₂ t o j : Word} {P : HeaderChainParams} {fast skip : Bool}
  {ctx : HeaderContext} {h h' : BlockHeader} {l : List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

/-- The code tests bit 0 of the flags with BT. -/
private theorem flag_bit (x : Word) :
    (BitVec.setWidth 32 x).getLsbD 0 = true ↔ x &&& 1#64 = 1#64 := by
  rw [show 1#64 = BitVec.twoPow 64 0 from rfl, BitVec.and_twoPow, BitVec.getLsbD_setWidth]
  cases x.getLsbD 0 <;> decide

private theorem half_word {n : Nat} (small : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [narrow_ofNat, wide_small (by omega)]

/-- The code compares 32 bits. -/
private theorem compact_word (x : Word) : BitVec.setWidth 32 x = (RV64.Chain.bitsOf x).toBitVec :=
  rfl

private theorem byte_flag {x : Word} (flag : BitVec.setWidth 8 x = if skip then 1#8 else 0#8) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 x))) =
      flagWord skip := by
  rw [flag]
  cases skip <;> rfl

/-- The rest of the function from the version rule on. -/
private theorem leads_askVersion (rt : Runtime G) (hashes : HashLibrary G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (points : Linked G.p BtcdCheckpointAMD64.image heap)
    (types : BtcdTypes S) (tables : BtcdTables G S) (head : HeaderAt G S (r 0) ctx.header)
    (checks : Checkpoints G S (r 8) w₁ w₂ good last)
    (table : ParamsAt G.base S (q 0) P.pow) (versions : VersionsAt S (q 0) P.version)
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
    (level : q 1 = BitVec.ofNat 64 ctx.height) (low : ctx.height < 2 ^ 31)
    (apart : Apart (r 8 + 240#64, 16) (r 4 + 18446744073709551296#64, 320))
    (word : readLE heap (r 8 + 240#64) 8 = w₁) (word' : readLE heap (r 8 + 248#64) 8 = w₂)
    (fine : ruleCode P fast ctx =
      if P.version.versionRule.check ctx = false then some 3 else none) :
    Leads G.p G.lib ⟨0x7c39ab#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩
        [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] cost
        fun q heap => ∃ e, ContextVerdict P fast skip ctx (good ctx.height ctx.header.hash) last e ∧
          RuleVerdict G m heap q e) := by
  have rule : P.version.versionRule.check ctx = true ↔ ¬OldVersion P.version ctx :=
    (P.version.versionRule.check_iff ctx).trans (P.version.versionRule_holds_iff ctx)
  refine leads_versionRule (a := r 0) (ctx := ctx) code head table versions now ?_ ?_ level low
    (fun g new => ?_) fun g old => ?_
  · rw [mid.top]
    simp only [subLiteral, BitVec.add_assoc, addLiterals]
    region
  · simp only [mid.top, subLiteral, BitVec.add_assoc, addLiterals, slot]
  · rw [ite_eq_right (by rw [rule.mpr new]; decide)] at fine
    refine leads_askCheckpoints rt hashes code points types tables head checks ready ?_ now
      spill slot slot₁ slot₂ slot₃ slot₄ low apart word word' fine
    exact { mid with }
  · rw [ite_eq_left (Bool.eq_false_iff.mpr fun new => rule.mp new old)] at fine
    refine (leads_oldVersion (m := m) (cost := cost) rt code types head ready ?_ ?_ rfl).mono
      fun t back => { back with out := ⟨_, .rule 3 fine, back.out⟩ }
    · exact { mid with }
    · go_state

set_option maxRecDepth 65536 in
/-- CheckBlockHeaderContext gets a header, the block before it, the flags, the
chain and a flag that skips the checkpoints. Bit 0 of the flags skips the rules
about the target and the time. -/
theorem leads_headerContext (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (sort : SortLibrary G) (hashes : HashLibrary G)
    (work : Linked G.p BtcdWorkAMD64.image m)
    (code : Linked G.p BtcdHeaderAMD64.image m) (context : Linked G.p BtcdContextAMD64.image m)
    (points : Linked G.p BtcdCheckpointAMD64.image m) (time : Linked G.p BtcdTimeAMD64.image m)
    (types : BtcdTypes S) (logs : LogTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (logger : Logger G S 0xfb1620#64 t o j)
    (ready : Ready G S r m [(r 4 + 8#64, 56), (r 8 + 240#64, 16)] [] (G.deep + 496 + 320)
      (50 * G.fee + 1264))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 56))
    (head : HeaderAt G S (r 0) h) (chain : CtxAt G S (r 3) (r 1) (h' :: l))
    (flags : r 7 &&& 1#64 = flagWord fast) (at_ : r 6 = chainTable)
    (net : NetworkAt G.base S (r 8) P.pow)
    (versions : VersionsAt S (readLE S.start (r 8 + 48#64) 8) P.version)
    (checks : Checkpoints G S (r 8) w₁ w₂ good last) 
    (flag' : BitVec.setWidth 8 (r 9) = if skip then 1#8 else 0#8)
    (word : readLE m (r 8 + 240#64) 8 = w₁) (word' : readLE m (r 8 + 248#64) 8 = w₂)
    (some : 0 < P.pow.powLimit) (bounds : P.pow.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h' :: l, (P.pow.deriveTarget x.bits).isSome)
    (fixed : P.pow.noRetargeting = true → ∀ x ∈ h' :: l, x.bits = P.pow.powLimitCompact) :
    Leads G.p G.lib ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64HeaderContextBase, r, f, m, fs⟩ [(r 4 + 8#64, 56), (r 8 + 240#64, 16)]
        (50 * G.fee + 1264) fun q heap =>
          ∃ e, ContextVerdict P fast skip (.onTop (h' :: l) h)
            (good (l.length + 1) h.hash) last e ∧ RuleVerdict G m heap q e) := by
  have shown : Shown (reads G.p) 8 (0xb04ee0#64, 64) := tables.blockNode.shown
  have own : Within S.I (0xb04ee0#64, 64) := tables.blockNode.constant.own
  have nodeHeight : readLE S.start 0xb04f00#64 8 = 0x7a2700#64 :=
    tables.blockNode.constant.read 32 8 0x7a2700 (by decide)
  have nodeTime : readLE S.start 0xb04f18#64 8 = 0x7a2740#64 :=
    tables.blockNode.constant.read 56 8 0x7a2740 (by decide)
  have shown₂ : Shown (reads G.p) 8 (0xb06c30#64, 72) := tables.chain.shown
  have own₂ : Within S.I (0xb06c30#64, 72) := tables.chain.constant.own
  have interval : readLE S.start 0xb06c48#64 8 = 0x7c5ee0#64 :=
    tables.chain.constant.read 24 8 0x7c5ee0 (by decide)
  have params : readLE S.start 0xb06c50#64 8 = 0x7c5ec0#64 :=
    tables.chain.constant.read 32 8 0x7c5ec0 (by decide)
  have shown₃ := globals.zone_shown
  have own₃ := globals.zone_own
  have local_ := globals.zone
  have shown₁ : Shown (reads G.p) _ _ := net.shown
  have own₁ := net.own
  have field₁ := net.field
  have blocks := net.interval
  have one := net.some
  have few := net.few
  have table := net.params
  generalize ptr : readLE S.start (r 8 + 48#64) 8 = a at table versions
  have shown₄ : Shown (reads G.p) _ _ := table.shown
  have own₄ := table.own
  have warp := table.first
  obtain ⟨list, eq⟩ := chain
  rw [ite_eq_right (by cases ·)] at eq
  have shown₅ : Shown (reads G.p) _ _ := list.1.shown
  have own₅ := list.1.own
  have height := list.1.height
  have stamp := list.1.time
  have low := list.1.low
  have shown₆ : Shown (reads G.p) _ _ := head.shown
  have own₆ := head.own
  have bits := head.bits
  have nanos := head.nanos
  have seconds := head.time
  xgo_start 312
  xgo_run
  xgo_run
  xgo_run
  xgo_run
  xgo_run
  simp only [narrow_ofNat, show BitVec.ofNat 32 l.length + 1#32 =
    BitVec.ofNat 32 (l.length + 1) from (BitVec.ofNat_add ..).symm,
    wide_small (show l.length < 2 ^ 32 by omega),
    wide_small (show l.length + 1 < 2 ^ 32 by omega)] at work code context points time ⊢
  cases fast with
  | true =>
    rw [ite_eq_left ((flag_bit _).mpr flags)]
    refine leads_askVersion (m := m) (cost := 50 * G.fee + 1264) (fast := true)
      (ctx := .onTop (h' :: l) h) rt hashes code points
      types tables head checks ?_ ?_ ready ?_ ?_ spill ?_ ?_ ?_ ?_ ?_ ?_ low ?_
      ?_ ?_ ?_
    · exact table
    · exact versions
    · xgo_midway
    · go_state
    all_goals try simp only [↓readPut, readMemory, BitVec.ushiftRight_zero]
    · exact byte_flag flag'
    · exact half_word low
    · rfl
    · region
    · exact ruleCode_fast
  | false =>
    rw [ite_eq_right fun set => absurd (flags.symm.trans ((flag_bit _).mp set)) (by decide)]
    xgo_run
    xgo_call leads_nextDifficulty (time := h.time) rt big math work code context tables logs
      types logger with q₁ heap ⟨next, clean, -⟩
    · exact ⟨list, (ite_eq_right (by cases ·)).symm⟩
    have target : P.requiredBits (.onTop (h' :: l) h) = bitsOf (q₁ 0) := by
      change (P.pow.getNextWorkRequired l.length (h' :: l) h.time).getD _ = _
      rw [next]
      rfl
    have large : h.time.toNat < 2 ^ 32 := h.time.toNat_lt
    have large' : h'.time.toNat < 2 ^ 32 := h'.time.toNat_lt
    have middle : medianTimePast (h' :: l) < 2 ^ 32 := by
      obtain ⟨x, -, eq⟩ := medianTimePast_mem (previous := h' :: l) (by simp)
      exact eq ▸ x.time.toNat_lt
    xgo_run
    rw [compact_word, compact_word, bitsOf_ofNat]
    refine leads_branch (fun same => ?_) fun other => ?_
    · have rule₁ : (HeaderContext.bitsRule P.requiredBits).Holds (.onTop (h' :: l) h) := by
        change h.bits = P.requiredBits (.onTop (h' :: l) h)
        rw [target]
        exact UInt32.toBitVec_inj.mp same.symm
      xgo_run
      xgo_call leads_medianTime (h := h') (l := l) rt sort code types tables globals with
        q₂ heap ⟨wall, ext, loc⟩
      · exact ⟨list, (ite_eq_right (by cases ·)).symm⟩
      xgo_run
      xgo_call leads_timeAfter time with q₃ heap late
      rw [stamp_toInt (by omega), stamp_toInt (by omega)] at late
      by_cases after : medianTimePast (h' :: l) < h.time.toNat
      · have rule₂ : HeaderContext.timeAfterMedianRule.Holds (.onTop (h' :: l) h) := after
        rw [ite_eq_left (by omega)] at late
        cases new : P.pow.enforceBip94 with
        | false =>
          have fine := ruleCode_version (P := P) rule₁ rule₂
            (HeaderContext.timewarpRule_holds_of_not_bip94 new _)
          rw [new, flagWord, ite_eq_right Bool.false_ne_true] at warp
          xgo_run
          rw [ite_eq_right (by rw [late]; decide)]
          xgo_run 523
          refine leads_askVersion (m := m) (cost := 50 * G.fee + 1264) (fast := false)
            (ctx := .onTop (h' :: l) h) rt hashes code points
            types tables head checks ?_ ?_ ready ?_ ?_ spill ?_ ?_ ?_ ?_ ?_ ?_ low
            ?_ ?_ ?_ fine
          · exact table
          · exact versions
          · xgo_midway
          · go_state
          all_goals try simp only [↓readPut, readMemory, BitVec.ushiftRight_zero]
          · exact byte_flag flag'
          · exact half_word low
          · exact half_word low
          · region
        | true =>
          rw [new, flagWord, ite_eq_left rfl] at warp
          xgo_run
          rw [ite_eq_right (by rw [late]; decide)]
          xgo_run
          xgo_run
          xgo_run
          xgo_run
          simp only [narrow_ofNat, wide_small (show P.pow.interval < 2 ^ 32 by omega)]
            at work code context points time ⊢
          xgo_run
          rw [show BitVec.ofNat 64 h'.time.toNat + 62135596800#64 =
            BitVec.ofNat 64 (h'.time.toNat + epoch) from (BitVec.ofNat_add ..).symm]
          xgo_call leads_noTimeWarp (n := l.length + 1) (k := P.pow.interval) (t := h.time.toNat)
            (t' := h'.time.toNat) rt code time types with q₄ heap
            ⟨type, fresh, error, broken, nil⟩
          · exact half_word low
          · exact half_word few
          · exact head.zone
          by_cases early : (l.length + 1) % P.pow.interval = 0 ∧ h.time.toNat + 600 < h'.time.toNat
          · have broken' : ruleCode P false (.onTop (h' :: l) h) = .some 43 :=
              ruleCode_warp rule₁ rule₂ fun rule => absurd
                ((HeaderContext.timewarpRule_holds_iff new _).mp rule early.1 h' rfl)
                (not_le.mpr early.2)
            rw [ite_eq_left early] at type fresh error broken now skirts
            simp only [errorSize, reduceCtorEq, ite_false] at type fresh error now skirts
            xgo_run
            xgo_return
            exact ⟨_, .rule 43 broken', .fail type (made _ (.head _)) error (broken 43 rfl)⟩
          · have fine := ruleCode_version (P := P) rule₁ rule₂
              ((HeaderContext.timewarpRule_holds_iff new (.onTop (h' :: l) h)).mpr
                fun first x mem => by
                  cases mem
                  exact not_lt.mp fun late => early ⟨first, late⟩)
            rw [ite_eq_right early] at type fresh error nil now skirts
            simp only [ite_true] at type
            clear fresh error broken nil
            xgo_run 523
            refine leads_askVersion (m := m) (cost := 50 * G.fee + 1264) (fast := false)
              (ctx := .onTop (h' :: l) h) rt hashes code points
              types tables head checks ?_ ?_ ready ?_ ?_ spill ?_ ?_ ?_ ?_ ?_ ?_
              low ?_ ?_ ?_ fine
            · exact table
            · exact versions
            · xgo_midway
            · go_state
            all_goals try simp only [↓readPut, readMemory, BitVec.ushiftRight_zero]
            · exact byte_flag flag'
            · exact half_word low
            · exact half_word low
            · region
      · have broken := ruleCode_time (P := P) rule₁ after
        rw [ite_eq_right (by omega)] at late
        xgo_run
        rw [ite_eq_left late]
        replace now := now.input own₆
        refine (leads_oldTime (m := m) (cost := 50 * G.fee + 1264) rt code types head ready ?_ ?_
          spill ?_ ?_).mono
            fun t back => { back with out := ⟨_, .rule 5 broken, back.out⟩ }
        · xgo_midway
        · go_state
        all_goals simp only [readMemory]
    have broken : ruleCode P false (.onTop (h' :: l) h) = .some 8 := ruleCode_bits fun same => by
      change h.bits = P.requiredBits (.onTop (h' :: l) h) at same
      exact other (by rw [← target, ← same])
    refine (leads_wrongBits (m := m) (cost := 50 * G.fee + 1264) rt code types ready ?_
      ?_).mono fun t back => { back with out := ⟨_, .rule 8 broken, back.out⟩ }
    · xgo_midway
    · go_state

end BtcLean.Impl.ISA.X86.Chain
