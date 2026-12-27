import BtcLean.Impl.ISA.RV64.Chain.SwitchPlan
import BtcLean.Impl.ISA.X86.Chain.BtcdSwitchRemove

/-!
  # btcd's reorganizeChain removes all blocks above the fork, on x86-64

  Checked claims:
  * `leads_switchStep`: one iteration of the loop removes a block.
  * `leads_switchDown`: the loop removes all blocks above the fork.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView back back_next triple_part
  word_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {J : RV64.Chain.VerifyPlace} {n status : List (Word × Nat)} {s s' : BestStore}
  {t g p back' base fs : Word} {l : List BlockHeader} {W W₀ : Word → Word} {c c' : CoinState}
  {P : BtcLean.Block} {xs ys F : List BtcLean.Block} {depth e k T : Nat} {q : Nat → Word}
  {o : Flags} {m : Memory}

/-- One iteration of the loop removes a block. -/
theorem leads_switchStep (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (undo : UndoLibrary G V C H.b g) (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth)
    (site : SwitchSite G S H g J)
    (plan : SwitchPlan G.base C S W₀ status c t l J.vs J.ws xs ys F P)
    (turn : RemoveTurn G V C S H J n s back' base p t W c xs ys F P depth k s' c' e q m)
    (head : SwitchHead J p (back S t k) k q) (lt : k < J.vs.length)
    (fits : c.count + switchCount xs + P.size ≤ T) (cheap : 3 * C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x7a5e49#64, q, o, m, fs⟩ fun out => out.pc = 0x7a5e49#64 ∧
      out.fsBase = fs ∧
      SwitchHead J p (back S t (k + 1)) (k + 1) out.regs ∧ ∃ s' c', RemoveTurn G V C S H J n s back'
        base p
        t W c xs ys F P depth (k + 1) s' c' (e - 3 * C.cost T) out.regs out.mem := by
  obtain ⟨run, chain, stored, loads, settled, view, status', clean, count, old, new, slots⟩ := turn
  have lt' : k < xs.length := plan.one ▸ lt
  have here : J.vs[k]? = some J.vs[k] := List.getElem?_eq_getElem lt
  have at_ : xs[k]? = some xs[k] := List.getElem?_eq_getElem lt'
  have node := plan.path k _ here
  have split : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons lt'
  have block := plan.down.2 k _ _ here at_
  have total := switchCount_take at_
  have most := switchCount_le (xs := xs) (k := k + 1)
  obtain ⟨B, atB, count⟩ := count
  obtain rfl : xs[k] = B := by
    rw [List.getElem?_append_left lt', at_] at atB
    exact Option.some.inj atB
  obtain ⟨Q, next⟩ : ∃ Q, (xs ++ [P])[k + 1]? = some Q :=
    ⟨_, List.getElem?_eq_getElem (by rw [List.length_append, List.length_singleton]; omega)⟩
  obtain ⟨found, a, tip⟩ := plan.parent next
  have bound := switchCount_next next
  rw [node] at here block
  rw [split] at run chain view
  obtain ⟨loaded, spent⟩ := old k _ le_rfl at_
  refine (leads_switchRemove (B := xs[k]) (P := Q) (vs := xs.drop (k + 1) ++ F) (a := a) (T := T)
    lib coins undo parts code deep site slots run here head chain settled view
    (congrArg (List.cons _) tip) tip.symm block.node (stored ▸ found) loaded spent block.passes
    (by omega) cheap).mono ?_
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩
    ⟨here₁, tls₁, head, s₁, j, status₁, clean₁, le, run, slots, one, two, three⟩
  dsimp only at here₁ tls₁ head run slots one two three
  subst here₁ tls₁
  rw [show S.data (back S t k) = back S t (k + 1) from back_next t k] at head run
  rw [← tip] at run
  refine ⟨rfl, rfl, head, s₁, _, run, rfl, stored, loads, settled, rfl, status₁.trans status',
    fun _ => clean₁, ⟨Q, next, ?_⟩, fun i B low some => ?_, ?_, slots⟩
  · dsimp only
    omega
  · obtain ⟨block, coins⟩ := old i B (by omega) some
    have less : i < J.vs.length := plan.one ▸ (List.getElem?_eq_some_iff.mp some).1
    have part := triple_part J.two less
    have p₁ : Part (J.two + BitVec.ofNat 64 (24 * i), 8) (J.two, 24 * J.vs.length) :=
      .trans (by region) part
    have p₂ : Part (J.two + BitVec.ofNat 64 (24 * i) + 8#64, 8) (J.two, 24 * J.vs.length) :=
      .trans (by region) part
    rw [one.read (word_part J.one less), two.read p₁, two.read p₂]
    refine ⟨block, coins, List.mem_append_left _ (List.mem_iff_getElem?.mpr ⟨i - (k + 1), ?_⟩)⟩
    rw [List.getElem?_drop, Nat.add_sub_cancel' low]
    exact some
  · exact new.same le_rfl three fun _ _ _ one => one

/-- The loop, from any of its iterations. -/
private theorem leads_switchFrom (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (undo : UndoLibrary G V C H.b g) (deep : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (plan : SwitchPlan G.base C S W₀ status c t l J.vs J.ws xs ys F P)
    (fits : c.count + switchCount xs + P.size ≤ T) (left : Nat) :
    ∀ (k : Nat) (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word) (o : Flags)
      (m : Memory),
      left + k = J.vs.length → Linked G.p SwitchPart.image m → Linked G.p C.code m →
      RemoveTurn G V C S H J n s back' base p t W c xs ys F P depth k s' c' e q m →
      SwitchHead J p (back S t k) k q → left * (3 * C.cost T) ≤ e →
      Leads G.p G.lib ⟨0x7a5e49#64, q, o, m, fs⟩ fun out => out.pc = 0x7a5e49#64 ∧
      out.fsBase = fs ∧
        SwitchHead J p (back S t J.vs.length) J.vs.length out.regs ∧ ∃ s' c', RemoveTurn G V C S H J
          n s back' base p t W c xs ys F P depth J.vs.length s' c' (e - left * (3 * C.cost T))
            out.regs
            out.mem := by
  induction left with
  | zero =>
    intro k s' c' e q o m eq _ _ turn head _
    obtain rfl : k = J.vs.length := by omega
    rw [Nat.zero_mul, Nat.sub_zero]
    exact .done ⟨rfl, rfl, head, s', c', turn⟩
  | succ left ih =>
    intro k s' c' e q o m eq parts code turn head cheap
    rw [Nat.succ_mul] at cheap ⊢
    refine ((leads_switchStep (T := T) lib coins undo parts code deep site plan turn head
      (by omega) fits (by omega)).frozen G.keep).bind ?_
    clear turn head
    rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, head, s₁, c₁, turn⟩, frozen⟩
    dsimp only at here₁ tls₁ head turn frozen
    x_transport frozen
    subst here₁ tls₁
    refine (ih (k + 1) s₁ c₁ _ q₁ g₁ heap₁ (by omega) parts code turn head (by omega)).mono ?_
    rintro out ⟨here, tls, head, s₂, c₂, turn⟩
    refine ⟨here, tls, head, s₂, c₂, ?_⟩
    rwa [Nat.sub_sub, Nat.add_comm (3 * C.cost T)] at turn

/-- The loop removes all blocks above the fork. -/
theorem leads_switchDown (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (undo : UndoLibrary G V C H.b g) (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (plan : SwitchPlan G.base C S W₀ status c t l J.vs J.ws xs ys F P)
    (turn : RemoveTurn G V C S H J n s back' base p t W c xs ys F P depth 0 s' c' e q m)
    (head : SwitchHead J p t 0 q) (fits : c.count + switchCount xs + P.size ≤ T)
    (cheap : J.vs.length * (3 * C.cost T) ≤ e) :
    Leads G.p G.lib ⟨0x7a5e49#64, q, o, m, fs⟩ fun out => out.pc = 0x7a5e49#64 ∧
      out.fsBase = fs ∧
      SwitchHead J p (back S t J.vs.length) J.vs.length out.regs ∧ ∃ s' c', RemoveTurn G V C S H J
        n s back' base p t W c xs ys F P depth J.vs.length s' c' (e - J.vs.length * (3 * C.cost T))
          out.regs out.mem :=
  leads_switchFrom lib coins undo deep site plan fits J.vs.length 0 s' c' e q o m rfl parts code
    turn head cheap

end BtcLean.Impl.ISA.X86.Chain
