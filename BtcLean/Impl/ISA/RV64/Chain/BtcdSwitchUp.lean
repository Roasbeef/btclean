import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchConnect
import BtcLean.Impl.ISA.RV64.Chain.ConnectTurn
import BtcLean.Impl.ISA.RV64.Chain.SwitchMissing

/-!
  # btcd's reorganizeChain connects the blocks of the other branch

  Checked claims:
  * `leads_switchNext`: one iteration of the loop connects a block, or the coin cache misses a
    coin.
  * `leads_switchUp`: the loop connects all blocks, or the coin cache misses a coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s s' : BestStore} {t f g p x back' : Word} {W : Word → Word}
  {c c' : CoinState} {ys F : List BtcLean.Block} {depth e k T : Nat} {q : Nat → Word} {m : Memory}

/-- This bounds the cost of one iteration. -/
def connectStepCost (G : Program) (C : CoinView) (T : Nat) : Nat :=
  3 * C.cost T + (G.fee + 80 * T)

/-- One iteration of the loop connects a block. -/
theorem leads_switchNext (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (type : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (up : Upward G C S c.stored J.ws ys F)
    (turn : ConnectTurn G V C S H J n s back' p t f W c ys F depth k x s' c' e q m)
    (head : ConnectHead J f x k q) (lt : k < J.ws.length) (even : back'.toNat % 2 = 0)
    (fits : c.count + switchCount ys ≤ T) (tall : F.length + ys.length < 2 ^ 31)
    (cheap : connectStepCost G C T ≤ e) :
    Leads G.p G.lib ⟨0x2dfeaa#64, q, m⟩ fun o =>
      (o.pc = 0x2dfeaa#64 ∧ ∃ x' s' c', ConnectHead J f x' (k + 1) o.regs ∧
        ConnectTurn G V C S H J n s back' p t f W c ys F depth (k + 1) x' s' c'
          (e - connectStepCost G C T) o.regs o.mem) ∨
      o.pc = back' ∧ o.regs 10 ≠ 0#64 ∧ o.regs 10 ≠ ruleErrorTable ∧
        o.regs 2 = H.sp + 248#64 ∧ o.regs 27 = G.thread ∧ ∃ x B s' q',
          SwitchMissing G V C S H J (switchFrame H.sp J) n s f W ys F depth k x B s'
            (e - connectStepCost G C T) q' o.mem := by
  unfold connectStepCost at cheap ⊢
  obtain ⟨run, tip, chain, stored, loads, settled, status, clean, count, exist, new, slots,
    fork⟩ := turn
  have lt' : k < ys.length := up.1 ▸ lt
  have here : J.ws[k]? = some J.ws[k] := List.getElem?_eq_getElem lt
  have at_ : ys[k]? = some ys[k] := List.getElem?_eq_getElem lt'
  have block := up.2 k _ _ here at_
  have total := switchCount_take at_
  have most := switchCount_le (xs := ys) (k := k + 1)
  have loaded := new k _ lt at_
  refine (leads_switchConnect (B := ys[k]) (T := T) rt lib coins type jumps parts code deep deep'
    site slots fork run here head (by rw [chain]) block.node settled (by rwa [chain])
    (by rw [chain, List.length_append, List.length_reverse, List.length_take]; omega)
    (by rw [chain]; exact block.passes) even (by omega) cheap).mono ?_
  rw [chain]
  rintro ⟨at₁, q₁, heap₁⟩ (⟨here₁, ok, head, s₁, j, status₁, clean₁, le, run, slots, fork, three⟩ |
    ⟨here₁, no, some, other, top, thread, q', state⟩)
  · dsimp only at here₁ head run slots fork three
    have next : (ys.take (k + 1)).reverse ++ F = ys[k] :: ((ys.take k).reverse ++ F) :=
      take_reverse at_
    refine .inl ⟨here₁, J.ws[k], s₁, { c' with
      chain := ys[k] :: ((ys.take k).reverse ++ F)
      view := none
      inputs := none
      count := j }, head, by rw [next]; exact run, here, next.symm, stored, loads, settled,
        status₁.trans status, clean₁, ?_, fun i B low some => ?_,
        new.same le_rfl three fun _ _ _ one => one, slots, fork⟩
    · dsimp only
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp low with less | rfl
      · exact exist i B less some
      · obtain rfl : ys[i] = B := Option.some.inj (at_.symm.trans some)
        exact ok
  · exact .inr ⟨here₁, some, other, top, thread, x, _, _, q', state, tip, status, clean, at_, exist,
      no⟩

/-- The loop, from any of its iterations. -/
private theorem leads_switchOn (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (type : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth) (site : SwitchSite G S H g J)
    (up : Upward G C S c.stored J.ws ys F) (even : back'.toNat % 2 = 0)
    (fits : c.count + switchCount ys ≤ T) (tall : F.length + ys.length < 2 ^ 31) (left : Nat) :
    ∀ (k : Nat) (x : Word) (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word)
      (m : Memory), left + k = J.ws.length → Linked G.p BtcdJumpsRV64.image m →
      Linked G.p SwitchPart.image m → Linked G.p C.code m →
      ConnectTurn G V C S H J n s back' p t f W c ys F depth k x s' c' e q m →
      ConnectHead J f x k q → left * connectStepCost G C T ≤ e →
      Leads G.p G.lib ⟨0x2dfeaa#64, q, m⟩ fun o =>
        (o.pc = 0x2dfeaa#64 ∧ ∃ x' s' c', ConnectHead J f x' J.ws.length o.regs ∧
          ConnectTurn G V C S H J n s back' p t f W c ys F depth J.ws.length x' s' c'
            (e - left * connectStepCost G C T) o.regs o.mem) ∨
        o.pc = back' ∧ o.regs 10 ≠ 0#64 ∧ o.regs 10 ≠ ruleErrorTable ∧
          o.regs 2 = H.sp + 248#64 ∧ o.regs 27 = G.thread ∧ ∃ j x B s' q',
            SwitchMissing G V C S H J (switchFrame H.sp J) n s f W ys F depth j x B s'
              (e - left * connectStepCost G C T) q' o.mem := by
  induction left with
  | zero =>
    intro k x s' c' e q m eq _ _ _ turn head _
    obtain rfl : k = J.ws.length := by omega
    rw [Nat.zero_mul, Nat.sub_zero]
    exact .done (.inl ⟨rfl, x, s', c', head, turn⟩)
  | succ left ih =>
    intro k x s' c' e q m eq jumps parts code turn head cheap
    rw [Nat.succ_mul] at cheap ⊢
    refine ((leads_switchNext (T := T) rt lib coins type jumps parts code deep deep' site up turn
      head (by omega) even fits tall (by omega)).frozen G.keep).bind ?_
    clear turn head
    rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, x₁, s₁, c₁, head, turn⟩ |
      ⟨here₁, some, other, top, thread, x₁, B, s₁, q', out⟩, frozen⟩
    · dsimp only at here₁ head turn frozen
      rv_transport frozen
      subst here₁
      refine (ih (k + 1) x₁ s₁ c₁ _ q₁ heap₁ (by omega) jumps parts code turn head
        (by omega)).mono ?_
      rw [Nat.sub_sub, Nat.add_comm (connectStepCost G C T)]
      exact fun _ => id
    · exact .done (.inr ⟨here₁, some, other, top, thread, k, x₁, B, s₁, q', out.state.less (.refl _)
        (fun r mem => ⟨r, mem, .refl⟩) (by omega), out.tip, out.status, out.clean, out.block,
        out.exist, out.missing⟩)

/-- The loop connects all blocks of the other branch, or the coin cache misses a coin. -/
theorem leads_switchUp (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (type : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (up : Upward G C S c.stored J.ws ys F)
    (turn : ConnectTurn G V C S H J n s back' p t f W c ys F depth 0 f s' c' e q m)
    (head : ConnectHead J f f 0 q) (even : back'.toNat % 2 = 0)
    (fits : c.count + switchCount ys ≤ T) (tall : F.length + ys.length < 2 ^ 31)
    (cheap : J.ws.length * connectStepCost G C T ≤ e) :
    Leads G.p G.lib ⟨0x2dfeaa#64, q, m⟩ fun o =>
      (o.pc = 0x2dfeaa#64 ∧ ∃ x' s' c', ConnectHead J f x' J.ws.length o.regs ∧
        ConnectTurn G V C S H J n s back' p t f W c ys F depth J.ws.length x' s' c'
          (e - J.ws.length * connectStepCost G C T) o.regs o.mem) ∨
      o.pc = back' ∧ o.regs 10 ≠ 0#64 ∧ o.regs 10 ≠ ruleErrorTable ∧
        o.regs 2 = H.sp + 248#64 ∧ o.regs 27 = G.thread ∧ ∃ j x B s' q',
          SwitchMissing G V C S H J (switchFrame H.sp J) n s f W ys F depth j x B s'
            (e - J.ws.length * connectStepCost G C T) q' o.mem :=
  leads_switchOn rt lib coins type deep deep' site up even fits tall J.ws.length 0 f s' c' e q m rfl
    jumps parts code turn head cheap

end BtcLean.Impl.ISA.RV64.Chain
