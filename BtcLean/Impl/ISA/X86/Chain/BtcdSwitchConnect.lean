import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectCoins
import BtcLean.Impl.ISA.RV64.Chain.Go.Triples
import BtcLean.Impl.ISA.X86.Chain.ConnectHead
import BtcLean.Impl.ISA.X86.Chain.HoldMemory
import BtcLean.Impl.ISA.X86.Chain.HoldMove
import BtcLean.Impl.ISA.X86.Chain.HoldSpend
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.SwitchParts
import BtcLean.Impl.ISA.X86.Chain.SwitchSite
import BtcLean.Impl.ISA.X86.Chain.SwitchSlots

/-!
  # btcd's reorganizeChain connects a block, on x86-64

  Checked claims:
  * `leads_switchConnect`: one iteration of the loop appends a block to the best chain, or the
    coin cache misses a coin and the function returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinState CoinView Constant Given IndexView cursor
  mem_elements
  word_owned word_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {J : RV64.Chain.VerifyPlace} {n : List (Word × Nat)} {s : BestStore}
  {t t' f g p v back' base fs : Word} {l : List BlockHeader} {W : Word → Word} {c : CoinState}
  {B : BtcLean.Block} {depth e k T : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- One iteration of the loop appends the block `B` to the best chain. If the coin cache misses a
coin, then the function returns an error, and nothing is known about the coins. -/
theorem leads_switchConnect (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (type : Constant S btcdAMD64SpentOutputTypeBase btcdAMD64SpentOutputType)
    (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (slots : SwitchSlots H.sp back' base H.b p t J m)
    (fork : readLE m (H.sp + 160#64) 8 = f)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e q m)
    (here : J.ws[k]? = some v) (head : ConnectHead J f t' k q)
    (tip : l = (C.after c.chain).headers) (node : ChainAt G.base S v (B.header :: l))
    (settled : c.ahead = none)
    (block : c.blocks (readLE m (J.three + BitVec.ofNat 64 (8 * k)) 8) B (c.chain.length + 1))
    (passes : BlockPasses C.pow C.params (C.after c.chain) B) (low : Canonical back')
    (fits : c.count + 3 * B.size ≤ T) (cheap : 3 * C.cost T + (G.fee + 80 * T) ≤ e) :
    Leads G.p G.lib ⟨0x7a5fe0#64, q, o, m, fs⟩ fun out =>
      (out.pc = 0x7a5fe0#64 ∧ out.fsBase = fs ∧ C.exist (C.after c.chain) B ∧
        ConnectHead J f v (k + 1) out.regs ∧
        ∃ s' j, s'.status = s.status ∧ s'.dirty = ∅ ∧ j ≤ c.count + 3 * B.size ∧
          HoldRun G V C S H (switchFrame H.sp J) n s' v (B.header :: l) W { c with
            chain := B :: c.chain
            view := none
            inputs := none
            count := j } depth (e - (3 * C.cost T + (G.fee + 80 * T))) out.regs out.mem ∧
          SwitchSlots H.sp back' base H.b p t J out.mem ∧
          readLE out.mem (H.sp + 160#64) 8 = f ∧ Same (J.three, 8 * J.ws.length) m out.mem) ∨
      out.pc = back' ∧ out.fsBase = fs ∧ ¬C.exist (C.after c.chain) B ∧ out.regs 0 ≠ 0#64 ∧
        out.regs 0 ≠ ruleErrorTable ∧ out.regs 5 = base ∧ HoldRegs G (H.sp + 264#64) out.regs ∧
          HoldState G.base V S H (switchFrame H.sp J) n { s with coins := [] } t' l W depth
            (e - (3 * C.cost T + (G.fee + 80 * T))) (holdRegs H.sp G.thread) out.mem := by
  obtain ⟨back, based, chain', down, up, old, place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₂, r₁, r₃, r₀⟩ := head
  have lt : k < J.ws.length := (List.getElem?_eq_some_iff.mp here).1
  have less : spendCount B < 2 ^ 20 := spendCount_small passes
  have less' := (spendCount_le B).trans B.strippedSize_le_size
  obtain ⟨y, mem, at_, some, elem, -⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  rw [at_] at r₂
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _
    (mem_elements mem)))))
  obtain ⟨-, elemType, value⟩ := elem
  have small : ¬(BitVec.ofNat 64 J.ws.length).toNat ≤ (BitVec.ofNat 64 k).toNat := by bv_omega
  have part₃ := word_part J.three lt
  have item₃ := word_owned own₃ lt
  have own₄ : Within S.I (0xa595c0#64, 48) := type.own
  have bytes : readLE S.start 0xa595c0#64 8 = 40#64 := type.read 0 8 40 (by decide)
  xhold_facts
  have far₃ : Away (J.three, 8 * J.ws.length) [(H.sp, 256), (H.sp + 256#64, 32)] := by region
  obtain ⟨d, place₃⟩ : ∃ d, J.three + BitVec.ofNat 64 (8 * k) = d := ⟨_, rfl⟩
  rw [place₃] at part₃ item₃ block
  have slot₃ : J.three + BitVec.ofNat 64 k <<< 3 = d := by bv_omega
  obtain ⟨shown₁, input₁, shown₂, input₂, method, even⟩ := id store
  have away₃ : Away (d, 8) [(H.sp, 256), (H.sp + 256#64, 32)] :=
    fun r mem => (far₃ r mem).mono part₃
  obtain ⟨w, data⟩ : ∃ w, readLE m d 8 = w := ⟨_, rfl⟩
  rw [data] at block
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  rw [ite_eq_right small]
  xgo_run
  rw [slot₃] at parts code ⊢
  xhold_call (run.enter lib coins ?_ ?_ ?_).count (B := B) (j := c.chain.length + 1) (T := T) lib
    coins code deep' ?_ ?_ ?_ passes.body.length.1 ?_ ?_ with [cs₁, k₁, q₁, g₁, heap] ⟨le₁, counted⟩
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).slice rt lib coins ?_ deep 40 (spendCount B) ?_ ?_ ?_
    ?_ (by decide) (by omega) (by omega) (by decide) ?_ with [q₂, g₂, heap] ⟨own₅, zeros⟩
  replace run := run.give coins (.head _)
  xgo_run
  by_cases ok : C.exist (C.after c.chain) B
  · xhold_call (run.enter lib coins ?_ ?_ ?_).store (B := B) (x := H.sp + 128#64) (d := q₂ 0)
      (T := T) lib coins code ok deep' ?_ ?_ ?_ ?_ cache' ?_ ?_ settled ?_ passes ?_ ?_ ?_ ?_
      (.head _) own₅ ?_ ?_ with [cs₂, k₂, q₃, g₃, heap] ⟨le₂, ok₂⟩
    xgo_run
    xhold_call (run.enter lib coins ?_ ?_ ?_).connect (B := B) (x := v) (T := T) coins code deep'
      ?_ ?_ ?_ ?_ tip node rfl ?_ (.inr ⟨?_, rfl⟩) passes ok ?_ ?_
      with [s₃, k₃, q₄, g₄, heap] ⟨ok₃, status, clean, le₃⟩
    obtain ⟨y', -, at', -, ⟨list, -⟩, next⟩ :=
      (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
    obtain rfl : y = y' := at_.symm.trans at'
    xgo_run
    rw [ite_eq_right lists.some.2]
    have more : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add k 1).symm
    rcases next with ⟨link, stop⟩ | ⟨link, other⟩
    · xgo_run 33
      refine .done (.inl ⟨rfl, rfl, ok, ⟨stop.symm, ?_, ?_, ?_⟩, s₃, k₃, status, clean, ?_,
      ((run.stores lib coins ?_ ?_).forget (c' := { c with
          chain := B :: c.chain
          view := none
          inputs := none
          count := k₃ }) coins rfl rfl (fun _ _ _ one => one) (fun _ _ one => .inl one)
            (.inl ⟨rfl, rfl⟩) settled rfl).less (.refl _)
            (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩)
      all_goals first
        | exact stop.symm
        | xhold_side
    · xgo_run
      rw [ite_eq_right other.symm]
      xgo_run 33
      refine .done (.inl ⟨rfl, rfl, ok, ⟨?_, ?_, ?_, ?_⟩, s₃, k₃, status, clean, ?_,
      ((run.stores lib coins ?_ ?_).forget (c' := { c with
          chain := B :: c.chain
          view := none
          inputs := none
          count := k₃ }) coins rfl rfl (fun _ _ _ one => one) (fun _ _ one => .inl one)
            (.inl ⟨rfl, rfl⟩) settled rfl).less (.refl _)
            (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩)
      all_goals xhold_side
  · have b₁ : readLE heap (H.sp + 256#64) 8 = back' := by
      simp only [readMemory, back]
    have b₀ : readLE heap (H.sp + 248#64) 8 = base := by
      simp only [readMemory, based]
    refine (run.enter lib coins ?_ ?_ ?_).missing (B := B) (x := H.sp + 128#64) (d := q₂ 0)
      (T := T) lib coins code ok deep' ?_ ?_ ?_ ?_ cache' ?_ ?_ settled ?_ passes ?_ ?_ ?_ ?_
      (.head _) own₅ ?_ ?_ fun q₃ g₃ heap out regs state spares frozen => ?_
    all_goals try xhold_side
    x_transport frozen
    have top := regs.top
    simp only [↓readPut, readKnown] at spares
    have b₃ : readLE heap (H.sp + 256#64) 8 = back' := by simp only [readMemory, b₁]
    have b₂ : readLE heap (H.sp + 248#64) 8 = base := by simp only [readMemory, b₀]
    have canon : Canonical (readLE heap (H.sp + 256#64) 8) := by
      rw [b₃]
      exact low
    xgo_run
    rw [ite_eq_right out.1]
    xgo_run
    refine .done (.inr ⟨rfl, rfl, ok, ?_, ?_, ?_, ?_, ?_⟩)
    · simp only [↓readPut, readKnown]
      exact out.1
    · simp only [↓readPut, readKnown]
      exact out.2
    · simp only [↓readPut, readKnown]
    · refine ⟨by simp only [↓readPut, readKnown], ?_, ?_, ?_, ?_⟩ <;>
        simp only [↓readPut, readKnown, Forward]
      exacts [regs.thread, regs.low, regs.high, regs.forward]
    · exact state.less (.refl _) (fun r mem => ⟨r, .tail _ mem, .refl⟩) (by omega)

end BtcLean.Impl.ISA.X86.Chain
