import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyFail

/-!
  # btcd's verifyReorganizationValidity marks the nodes behind a failed check on x86-64

  Checked claims:
  * `leads_failLoop`: the function marks all nodes behind the block and returns the error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinState CoinView Given IndexView cursor)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v x y w p g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k N : Nat} {q : Nat → Word} {o : Flags} {m : Memory}
  {xs : List BtcLean.Block}

/-- The loop, from any of its iterations. The first of its nodes has the index `k`. -/
private theorem leads_failFrom (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (deep : G.deep + 512 ≤ depth) (site : VerifySite G S H g J)
    (known : ∀ v ∈ J.ws, (v + 112#64, 1) ∈ s.status)
    (chain : ∀ v ∈ J.ws, ∃ h a, ChainAt G.base S v (h :: a)) (nodup : J.ws.Nodup)
    (low : Canonical J.back) (left : Nat) :
    ∀ (i : Nat) (s' : BestStore) (e : Nat) (q : Nat → Word) (o : Flags) (m : Memory) (fs : Word),
      left + i = J.ws.length → k ≤ i → Linked G.p VerifyPart.image m →
      Linked G.p BtcdLockAMD64.image m → Linked G.p BtcdIndexAMD64.image m →
      FailSlots H.sp H.b J.back J.base x m → StoreMoved s s' → s'.dirty.card + left ≤ N →
      HoldRun G V C S H (verifyFrame H.sp J) n s' t l (raise W ((J.ws.take i).drop k) 8#64) c depth
        e q m → q 2 = cursor J.ls i → left * V.total N ≤ e →
      Leads G.p G.lib ⟨0x7a71eb#64, q, o, m, fs⟩ fun out => out.pc = J.back ∧ out.fsBase = fs ∧
        VerifyExit G H.sp J out.regs ∧
        readLE out.mem (H.sp + 416#64) 8 = ruleErrorTable ∧
        readLE out.mem (H.sp + 424#64) 8 = x ∧ ∃ s'' q'',
          StoreMoved s s'' ∧ s''.dirty.card ≤ N ∧ HoldRun G V C S H (verifyFrame H.sp J) n s'' t l
            (raise W (J.ws.drop k) 8#64) c depth (e - left * V.total N) q'' out.mem := by
  induction left with
  | zero =>
    intro i s' e q o m fs eq _ parts _ _ slots moved few run head _
    obtain rfl : i = J.ws.length := by omega
    have lists := site.lists.same fun r mem => run.quiet r (site.kept r mem)
    rw [lists.two.stop le_rfl] at head
    refine (leads_failLast lib coins parts site slots run head low).mono ?_
    rintro ⟨_, r, _, heap, _⟩ ⟨here, tls, exit, table, error, run⟩
    dsimp only at here tls exit table error run
    refine ⟨here, tls, exit, table, error, s', q, moved, by omega, ?_⟩
    rw [List.take_length] at run
    exact run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (Nat.sub_le _ _)
  | succ left ih =>
    intro i s' e q o m fs eq le parts locks states slots moved few run head cheap
    have lt : i < J.ws.length := by omega
    have here : J.ws[i]? = some J.ws[i] := List.getElem?_eq_getElem lt
    have mem := List.getElem_mem lt
    obtain ⟨h, a, chain'⟩ := chain _ mem
    have total := lib.mono (show s'.dirty.card ≤ N by omega)
    have next : (J.ws.take (i + 1)).drop k = (J.ws.take i).drop k ++ [J.ws[i]] := by
      rw [List.take_add_one, here, Option.toList_some, List.drop_append_of_le_length]
      rw [List.length_take]
      omega
    have out : J.ws[i] ∉ (J.ws.take i).drop k := fun mem =>
      fresh_take nodup here (List.mem_of_mem_drop mem)
    rw [Nat.succ_mul] at cheap ⊢
    refine ((leads_failStep lib coins parts locks states deep site slots run head here
      (moved.status ▸ known _ mem) chain' (by omega)).frozen G.keep).bind ?_
    clear run slots head
    rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, head, slots, hs, run⟩, frozen⟩
    dsimp only at here₁ tls₁ head slots run frozen
    x_transport frozen
    subst here₁ tls₁
    rw [raise_push out, ← next] at run
    have card := Finset.card_insert_le J.ws[i] s'.dirty
    refine (ih (i + 1) { s' with marks := hs, dirty := insert J.ws[i] s'.dirty } _ q₁ g₁ heap₁ _
      (by omega) (by omega) parts locks states slots (moved.trans ⟨rfl, rfl, rfl⟩)
      (by dsimp only; omega) run head (by omega)).mono ?_
    rintro out ⟨here, tls, exit, table, error, s₂, q₂, moved, few, run⟩
    exact ⟨here, tls, exit, table, error, s₂, q₂, moved, few,
      run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega)⟩

/-- The function marks the node of the block and all nodes behind it, and it returns the
error. -/
theorem leads_failLoop (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m) (locks : Linked G.p BtcdLockAMD64.image m)
    (states : Linked G.p BtcdIndexAMD64.image m) (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (known : ∀ v ∈ J.ws, (v + 112#64, 1) ∈ s.status)
    (chain : ∀ v ∈ J.ws, ∃ h a, ChainAt G.base S v (h :: a)) (nodup : J.ws.Nodup)
    (low : Canonical J.back) (slots : VerifySlots H.sp H.b p J m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m) (error : q 0 = ruleErrorTable)
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l (raise W (J.ws.take k) 2#64) c
      depth e q m)
    (here : J.ws[k]? = some v) (few : s.dirty.card + (J.ws.length - k) ≤ N)
    (cheap : (J.ws.length - k) * V.total N ≤ e) :
    Leads G.p G.lib ⟨0x7a7085#64, q, o, m, fs⟩ fun out => out.pc = J.back ∧ out.fsBase = fs ∧
      VerifyExit G H.sp J out.regs ∧
      readLE out.mem (H.sp + 416#64) 8 = ruleErrorTable ∧
      readLE out.mem (H.sp + 424#64) 8 = q 3 ∧ ∃ s' q',
        StoreMoved s s' ∧ s'.dirty.card ≤ N ∧ HoldRun G V C S H (verifyFrame H.sp J) n s' t l
          (refuse W J.ws k v) c depth (e - (J.ws.length - k) * V.total N) q' out.mem := by
  obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.mp here
  have mem : v ∈ J.ws := value ▸ List.getElem_mem lt
  obtain ⟨h, a, chain'⟩ := chain v mem
  have total := lib.mono (show s.dirty.card ≤ N by omega)
  have card := Finset.card_insert_le v s.dirty
  rw [show J.ws.length - k = (J.ws.length - (k + 1)) + 1 by omega] at few cheap ⊢
  rw [Nat.succ_mul] at cheap ⊢
  refine ((leads_failFirst lib coins parts locks states deep site slots cells error run here
    (known v mem) chain' (by omega)).frozen G.keep).bind ?_
  clear run slots cells
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, head, slots, hs, run⟩, frozen⟩
  dsimp only at here₁ tls₁ head slots run frozen
  x_transport frozen
  subst here₁ tls₁
  refine (leads_failFrom (s := s) (k := k + 1) (W := withFlag (raise W (J.ws.take k) 2#64) v 4#64)
    (N := N) lib coins deep site known chain nodup low (J.ws.length - (k + 1)) (k + 1)
    { s with marks := hs, dirty := insert v s.dirty } _ q₁ g₁ heap₁ _ (by omega) le_rfl parts locks
    states slots ⟨rfl, rfl, rfl⟩ (by dsimp only; omega)
    (by
      rwa [List.drop_eq_nil_of_le (by rw [List.length_take]; omega), raise_nil])
    head (by omega)).mono ?_
  rintro out ⟨here, tls, exit, table, error, s₂, q₂, moved, few, run⟩
  exact ⟨here, tls, exit, table, error, s₂, q₂, moved, few,
    run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega)⟩

end BtcLean.Impl.ISA.X86.Chain
