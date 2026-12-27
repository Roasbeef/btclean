import BtcLean.Impl.ISA.RV64.Chain.SwitchPlan
import BtcLean.Impl.ISA.X86.Chain.BtcdSwitchConnect
import BtcLean.Impl.ISA.X86.Chain.ConnectTurn
import BtcLean.Impl.ISA.X86.Chain.SwitchMissing

/-!
  # btcd's reorganizeChain connects the blocks of the other branch, on x86-64

  Checked claims:
  * `leads_switchNext`: one iteration of the loop connects a block, or the coin cache misses a
    coin.
  * `leads_switchUp`: the loop connects all blocks, or the coin cache misses a coin.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Constant Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {J : RV64.Chain.VerifyPlace} {n : List (Word × Nat)} {s s' : BestStore}
  {t f g p x back' base fs : Word} {W : Word → Word} {c c' : CoinState}
  {ys F : List BtcLean.Block} {depth e k T : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

/-- This bounds the cost of one iteration. -/
def connectStepCost (G : Program) (C : CoinView) (T : Nat) : Nat :=
  3 * C.cost T + (G.fee + 80 * T)

/-- One iteration of the loop connects a block. -/
theorem leads_switchNext (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (type : Constant S btcdAMD64SpentOutputTypeBase btcdAMD64SpentOutputType)
    (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (up : Upward G.base C S c.stored J.ws ys F)
    (turn : ConnectTurn G V C S H J n s back' base p t f W c ys F depth k x s' c' e q m)
    (head : ConnectHead J f x k q) (lt : k < J.ws.length) (low : Canonical back')
    (fits : c.count + switchCount ys ≤ T) (cheap : connectStepCost G C T ≤ e) :
    Leads G.p G.lib ⟨0x7a5fe0#64, q, o, m, fs⟩ fun out =>
      (out.pc = 0x7a5fe0#64 ∧ out.fsBase = fs ∧ ∃ x' s' c', ConnectHead J f x' (k + 1) out.regs ∧
        ConnectTurn G V C S H J n s back' base p t f W c ys F depth (k + 1) x' s' c'
          (e - connectStepCost G C T) out.regs out.mem) ∨
      out.pc = back' ∧ out.fsBase = fs ∧ out.regs 0 ≠ 0#64 ∧ out.regs 0 ≠ ruleErrorTable ∧
        out.regs 5 = base ∧ HoldRegs G (H.sp + 264#64) out.regs ∧ ∃ x B s',
          SwitchMissing G V C S H J (switchFrame H.sp J) n s f W ys F depth k x B s'
            (e - connectStepCost G C T) out.mem := by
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
  refine (leads_switchConnect (B := ys[k]) (T := T) rt lib coins type parts code deep deep'
    site slots fork run here head (by rw [chain]) block.node settled (by rwa [chain])
    (by rw [chain]; exact block.passes) low (by omega) cheap).mono ?_
  rw [chain]
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩
    (⟨here₁, tls₁, ok, head, s₁, j, status₁, clean₁, le, run, slots, fork, three⟩ |
      ⟨here₁, tls₁, no, some, other, fp, regs, state⟩)
  · dsimp only at here₁ tls₁ head run slots fork three
    have next : (ys.take (k + 1)).reverse ++ F = ys[k] :: ((ys.take k).reverse ++ F) :=
      take_reverse at_
    refine .inl ⟨here₁, tls₁, J.ws[k], s₁, { c' with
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
  · exact .inr ⟨here₁, tls₁, some, other, fp, regs, x, _, _, state, tip, status, clean, at_,
      exist, no⟩

/-- The loop, from any of its iterations. -/
private theorem leads_switchOn (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b)
    (type : Constant S btcdAMD64SpentOutputTypeBase btcdAMD64SpentOutputType)
    (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth) (site : SwitchSite G S H g J)
    (up : Upward G.base C S c.stored J.ws ys F) (low : Canonical back')
    (fits : c.count + switchCount ys ≤ T) (left : Nat) :
    ∀ (k : Nat) (x : Word) (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word)
      (o : Flags) (m : Memory), left + k = J.ws.length → Linked G.p SwitchPart.image m → Linked G.p
        C.code m →
      ConnectTurn G V C S H J n s back' base p t f W c ys F depth k x s' c' e q m →
      ConnectHead J f x k q → left * connectStepCost G C T ≤ e →
      Leads G.p G.lib ⟨0x7a5fe0#64, q, o, m, fs⟩ fun out =>
        (out.pc = 0x7a5fe0#64 ∧ out.fsBase = fs ∧ ∃ x' s' c',
          ConnectHead J f x' J.ws.length out.regs ∧
          ConnectTurn G V C S H J n s back' base p t f W c ys F depth J.ws.length x' s' c'
            (e - left * connectStepCost G C T) out.regs out.mem) ∨
        out.pc = back' ∧ out.fsBase = fs ∧ out.regs 0 ≠ 0#64 ∧ out.regs 0 ≠ ruleErrorTable ∧
          out.regs 5 = base ∧ HoldRegs G (H.sp + 264#64) out.regs ∧ ∃ j x B s',
            SwitchMissing G V C S H J (switchFrame H.sp J) n s f W ys F depth j x B s'
              (e - left * connectStepCost G C T) out.mem := by
  induction left with
  | zero =>
    intro k x s' c' e q o m eq _ _ turn head _
    obtain rfl : k = J.ws.length := by omega
    rw [Nat.zero_mul, Nat.sub_zero]
    exact .done (.inl ⟨rfl, rfl, x, s', c', head, turn⟩)
  | succ left ih =>
    intro k x s' c' e q o m eq parts code turn head cheap
    rw [Nat.succ_mul] at cheap ⊢
    refine ((leads_switchNext (T := T) rt lib coins type parts code deep deep' site up turn
      head (by omega) low fits (by omega)).frozen G.keep).bind ?_
    clear turn head
    rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, x₁, s₁, c₁, head, turn⟩ |
      ⟨here₁, tls₁, some, other, fp, regs, x₁, B, s₁, out⟩, frozen⟩
    · dsimp only at here₁ tls₁ head turn frozen
      x_transport frozen
      subst here₁ tls₁
      refine (ih (k + 1) x₁ s₁ c₁ _ q₁ g₁ heap₁ (by omega) parts code turn head
        (by omega)).mono ?_
      rw [Nat.sub_sub, Nat.add_comm (connectStepCost G C T)]
      exact fun _ => id
    · exact .done (.inr ⟨here₁, tls₁, some, other, fp, regs, k, x₁, B, s₁, out.state.less
        (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega), out.tip, out.status, out.clean,
        out.block, out.exist, out.missing⟩)

/-- The loop connects all blocks of the other branch, or the coin cache misses a coin. -/
theorem leads_switchUp (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (type : Constant S btcdAMD64SpentOutputTypeBase btcdAMD64SpentOutputType)
    (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (up : Upward G.base C S c.stored J.ws ys F)
    (turn : ConnectTurn G V C S H J n s back' base p t f W c ys F depth 0 f s' c' e q m)
    (head : ConnectHead J f f 0 q) (low : Canonical back')
    (fits : c.count + switchCount ys ≤ T) (cheap : J.ws.length * connectStepCost G C T ≤ e) :
    Leads G.p G.lib ⟨0x7a5fe0#64, q, o, m, fs⟩ fun out =>
      (out.pc = 0x7a5fe0#64 ∧ out.fsBase = fs ∧ ∃ x' s' c',
        ConnectHead J f x' J.ws.length out.regs ∧
        ConnectTurn G V C S H J n s back' base p t f W c ys F depth J.ws.length x' s' c'
          (e - J.ws.length * connectStepCost G C T) out.regs out.mem) ∨
      out.pc = back' ∧ out.fsBase = fs ∧ out.regs 0 ≠ 0#64 ∧ out.regs 0 ≠ ruleErrorTable ∧
        out.regs 5 = base ∧ HoldRegs G (H.sp + 264#64) out.regs ∧ ∃ j x B s',
          SwitchMissing G V C S H J (switchFrame H.sp J) n s f W ys F depth j x B s'
            (e - J.ws.length * connectStepCost G C T) out.mem :=
  leads_switchOn rt lib coins type deep deep' site up low fits J.ws.length 0 f s' c' e q o m rfl
    parts code turn head cheap

end BtcLean.Impl.ISA.X86.Chain
