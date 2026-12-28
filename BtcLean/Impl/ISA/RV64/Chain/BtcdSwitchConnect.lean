import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectCoins
import BtcLean.Impl.ISA.RV64.Chain.ConnectHead
import BtcLean.Impl.ISA.RV64.Chain.Go.Constant
import BtcLean.Impl.ISA.RV64.Chain.HoldMemory
import BtcLean.Impl.ISA.RV64.Chain.HoldMove
import BtcLean.Impl.ISA.RV64.Chain.HoldSpend
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.SwitchParts
import BtcLean.Impl.ISA.RV64.Chain.SwitchSite
import BtcLean.Impl.ISA.RV64.Chain.SwitchSlots

/-!
  # btcd's reorganizeChain connects a block

  Checked claims:
  * `leads_switchConnect`: one iteration of the loop appends a block to the best chain, or the
    coin cache misses a coin and the function returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t t' f g p v back' : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {B : BtcLean.Block} {depth e k T : Nat} {q : Nat → Word}
  {m : Memory}

set_option maxRecDepth 65536 in
/-- One iteration of the loop appends the block `B` to the best chain. If the coin cache misses a
coin, then the function returns an error, and nothing is known about the coins. -/
theorem leads_switchConnect (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (type : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (slots : SwitchSlots H.sp back' H.b p t J m)
    (fork : readLE m (H.sp + 160#64) 8 = f)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s t' l W c depth e q m)
    (here : J.ws[k]? = some v) (head : ConnectHead J f t' k q)
    (tip : l = (C.after c.chain).headers) (node : ChainAt G S v (B.header :: l))
    (settled : c.ahead = none)
    (block : c.blocks (readLE m (J.three + BitVec.ofNat 64 (8 * k)) 8) B (c.chain.length + 1))
    (tall : c.chain.length + 1 < 2 ^ 31)
    (passes : BlockPasses C.pow C.params (C.after c.chain) B) (even : back'.toNat % 2 = 0)
    (fits : c.count + 3 * B.size ≤ T) (cheap : 3 * C.cost T + (G.fee + 80 * T) ≤ e) :
    Leads G.p G.lib ⟨0x2dfeaa#64, q, m⟩ fun o =>
      (o.pc = 0x2dfeaa#64 ∧ C.exist (C.after c.chain) B ∧ ConnectHead J f v (k + 1) o.regs ∧
        ∃ s' j, s'.status = s.status ∧ s'.dirty = ∅ ∧ j ≤ c.count + 3 * B.size ∧
          HoldRun G V C S H (switchFrame H.sp J) n s' v (B.header :: l) W { c with
            chain := B :: c.chain
            view := none
            inputs := none
            count := j } depth (e - (3 * C.cost T + (G.fee + 80 * T))) o.regs o.mem ∧
          SwitchSlots H.sp back' H.b p t J o.mem ∧ readLE o.mem (H.sp + 160#64) 8 = f ∧
          Same (J.three, 8 * J.ws.length) m o.mem) ∨
      o.pc = back' ∧ ¬C.exist (C.after c.chain) B ∧ o.regs 10 ≠ 0#64 ∧
        o.regs 10 ≠ ruleErrorTable ∧ o.regs 2 = H.sp + 248#64 ∧ o.regs 27 = G.thread ∧ ∃ q',
          HoldState G V S H (switchFrame H.sp J) n { s with coins := [] } t' l W depth
            (e - (3 * C.cost T + (G.fee + 80 * T))) q' o.mem := by
  obtain ⟨back, chain', down, up, old, place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₈⟩ := head
  have lt : k < J.ws.length := (List.getElem?_eq_some_iff.mp here).1
  have less : spendCount B < 2 ^ 20 := spendCount_small passes
  have less' := (spendCount_le B).trans B.strippedSize_le_size
  obtain ⟨y, mem, at_, some, elem, -⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  rw [at_] at r₅
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _
    (mem_elements mem)))))
  obtain ⟨-, elemType, value⟩ := elem
  have small : ¬(BitVec.ofNat 64 J.ws.length).toNat ≤ (BitVec.ofNat 64 k).toNat := by bv_omega
  have part₃ := word_part J.three lt
  have item₃ := word_owned own₃ lt
  have own₄ : Within S.I (0x543220#64, 48) := type.own
  have bytes : readLE S.start 0x543220#64 8 = 40#64 := type.read 0 8 40 (by decide)
  hold_facts
  have far₃ : Away (J.three, 8 * J.ws.length) [(H.sp, 248), (H.sp + 256#64, 24)] := by region
  obtain ⟨d, place₃⟩ : ∃ d, J.three + BitVec.ofNat 64 (8 * k) = d := ⟨_, rfl⟩
  rw [place₃] at part₃ item₃ block
  have slot₃ : BitVec.ofNat 64 k <<< 3 + J.three = d := by bv_omega
  have away₃ : Away (d, 8) [(H.sp, 248), (H.sp + 256#64, 24)] :=
    fun r mem => (far₃ r mem).mono part₃
  obtain ⟨w, data⟩ : ∃ w, readLE m d 8 = w := ⟨_, rfl⟩
  rw [data] at block
  go_run
  rw [ite_eq_right some]
  go_run
  rw [ite_eq_right small]
  go_run 54
  rw [slot₃]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).count (B := B) (j := c.chain.length + 1) (T := T) lib
    coins code deep' ?_ ?_ ?_ passes.body.length.1 ?_ ?_ ?_ with [cs₁, k₁, q₁, heap] ⟨le₁, counted⟩
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).slice rt lib coins ?_ deep 40 (spendCount B) ?_ ?_ ?_
    ?_ (by decide) (by omega) (by omega) (by decide) ?_ ?_ with [q₂, heap] ⟨own₅, zeros⟩
  replace run := run.give coins (.head _)
  go_run
  by_cases ok : C.exist (C.after c.chain) B
  · hold_call (run.scratch lib coins ?_ ?_ ?_).store (B := B) (x := H.sp + 128#64) (d := q₂ 10)
      (T := T) lib coins code ok deep' ?_ ?_ ?_ cache' ?_ ?_ settled ?_ tall passes ?_
      ?_ ?_ ?_ (.head _)
      own₅ ?_ ?_ ?_ with [cs₂, k₂, q₃, heap] ⟨le₂, ok₂⟩
    go_run
    hold_call (run.scratch lib coins ?_ ?_ ?_).connect (B := B) (x := v) (T := T) coins code deep'
      ?_ ?_ ?_ ?_ tip node rfl ?_ (.inr ⟨?_, rfl⟩) passes ok ?_ ?_ ?_
      with [s₃, k₃, q₄, heap] ⟨ok₃, status, clean, le₃⟩
    obtain ⟨y', -, at', -, ⟨list, -⟩, next⟩ :=
      (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
    obtain rfl : y = y' := at_.symm.trans at'
    go_run
    rw [ite_eq_right lists.some.2]
    have more : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add k 1).symm
    rcases next with ⟨link, stop⟩ | ⟨link, other⟩
    · go_run 10
      refine .done (.inl ⟨rfl, ok, ⟨stop.symm, ?_, ?_, ?_⟩, s₃, k₃, status, clean, ?_,
        ((run.scratch lib coins ?_ ?_ ?_).forget (c' := { c with
          chain := B :: c.chain
          view := none
          inputs := none
          count := k₃ }) coins rfl rfl (fun _ _ _ one => one) (fun _ _ one => .inl one)
            (.inl ⟨rfl, rfl⟩) settled rfl).less (.refl _)
            (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩)
      all_goals hold_side
    · go_run
      rw [ite_eq_right other.symm]
      go_run 10
      refine .done (.inl ⟨rfl, ok, ⟨?_, ?_, ?_, ?_⟩, s₃, k₃, status, clean, ?_,
        ((run.scratch lib coins ?_ ?_ ?_).forget (c' := { c with
          chain := B :: c.chain
          view := none
          inputs := none
          count := k₃ }) coins rfl rfl (fun _ _ _ one => one) (fun _ _ one => .inl one)
            (.inl ⟨rfl, rfl⟩) settled rfl).less (.refl _)
            (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩)
      all_goals hold_side
  · hold_call (run.scratch lib coins ?_ ?_ ?_).missing (B := B) (x := H.sp + 128#64) (d := q₂ 10)
      (T := T) lib coins code ok deep' ?_ ?_ ?_ cache' ?_ ?_ settled ?_ tall passes ?_
      ?_ ?_ ?_ (.head _)
      own₅ ?_ ?_ ?_ with [q₃, heap] ⟨some₂, other₂⟩
    go_run
    rw [ite_eq_right some₂]
    go_run
    rw [even_target _ even]
    refine .done (.inr ⟨rfl, ok, some₂, other₂, ?_, ?_, q₃, run.less (.refl _)
      (fun r mem => ⟨r, .tail _ mem, .refl⟩) ?_⟩)
    all_goals hold_side
    exact run.thread

end BtcLean.Impl.ISA.RV64.Chain
