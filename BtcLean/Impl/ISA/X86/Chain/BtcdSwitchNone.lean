import BtcLean.Impl.ISA.X86.Chain.BtcdSwitchDone
import BtcLean.Impl.ISA.X86.Chain.BtcdSwitchFork
import BtcLean.Impl.ISA.X86.Chain.BtcdSwitchView
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyNone
import BtcLean.Impl.ISA.X86.Chain.HoldFrame

/-!
  # btcd's reorganizeChain for two empty lists on x86-64

  The function calls verifyReorganizationValidity, creates a view, and writes its log
  lines.

  Checked claims:
  * `leads_reorganizeNone`: for two empty lists the function returns without an error, and the
    best chain stays.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView frame_nat listRanges same_all
  same_off)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp D L back base t₁ o₁ f₁ fs : Word}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth d e : Nat} {q : Nat → Word}
  {o : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- For two empty lists the best chain stays. -/
theorem leads_reorganizeNone (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (types : SwitchTypes S) (types' : BtcdTypes S)
    (logs : LogTypes S) (logger : InfoLogger G S 0xfb1620#64 t₁ o₁ f₁)
    (views : Linked G.p BtcdViewAMD64.image m) (starts : Linked G.p SwitchPart.image m)
    (parts : Linked G.p VerifyPart.image m)
    (run : HoldCall G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 256#64)
    (split : d + 256 ≤ depth) (deep : G.deep + 512 ≤ d)
    (use : Covered [(sp + 256#64, 32)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(sp + 256#64, 32)])
    (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ [(sp + 256#64, 32)] ++ b, Hits u x)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 256#64, 32))
    (link : readLE m (sp + 256#64) 8 = back) (saved : q 5 = base) (a₀ : q 0 = H.b) (a₁ : q 3 = D)
    (a₂ : q 1 = L)
    (lists : SwitchLists G m D L [] [] [] [])
    (kept : ∀ r ∈ listRanges D L [] [], r ∈ b ++ H.kept)
    (tip : l = (C.after c.chain).headers) (settled : c.ahead = none)
    (store : StoreSite G S H.b g) (cache : Shown (reads G.p) 8 (H.b + 184#64, 8))
    (cache' : Within S.I (H.b + 184#64, 8)) (cheap : 13 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x7a5d00#64, q, o, m, fs⟩ fun out => out.pc = back ∧ out.fsBase = fs ∧
      out.regs 0 = 0#64 ∧ out.regs 3 = 0#64 ∧ out.regs 5 = base ∧ (∀ r ∈ b, Same r m out.mem) ∧
      ∃ cs, HoldRun G V C S H f n { s with coins := cs } t l W
        { c with view := none, inputs := none } depth (e - 13 * G.fee) out.regs out.mem := by
  have was := run
  have low : Canonical back := by
    rw [← link, ← at_]
    exact run.link
  have sub : sp = H.sp - BitVec.ofNat 64 256 := by rw [at_]; bv_omega
  have top' : q 4 = sp + 256#64 := run.regs.top.trans at_
  have bound : (readLE S.start (G.thread + 16#64) 8).toNat < _ := run.now.stack.bound_below
    (n := 120) (e := 18446744073709551496) rfl
    (by omega)
  rw [at_] at bound
  have guard : Shown (reads G.p) 8 (G.thread + 16#64, 8) := run.now.world.guard
  have guard_in : Within S.I (G.thread + 16#64, 8) := run.now.world.guard_in
  obtain ⟨-, thread, low_zero, high_zero, forward⟩ := id run.regs
  have frame : Owned (reads G.p) (writes G.p) _ _ :=
    run.now.stack.owned (n := 256) (by omega) (by decide)
  rw [← sub] at frame
  have high : sp.toNat + 256 ≤ G.top := by
    have below : G.heap.floor + depth ≤ H.sp.toNat := run.now.stack.low
    have top : H.sp.toNat ≤ G.top := run.now.stack.high
    rw [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have run := run.enter (d := d) (a := [(sp + 256#64, 32)]) (q' := X86.put q 4 (sp + 8#64))
    sub split (by decide) (by decide) use (List.pairwise_singleton _ _) leave far (by hold_regs)
  simp only [BitVec.add_assoc, addLiterals] at bound
  have still := run.now.world.still
  have skirts := run.now.skirts
  have apart := run.apart
  xgo_run
  rw [ite_eq_right (Nat.not_le.mpr bound)]
  xgo_run
  xhold_call HoldCall.call (z := holdArgs sp) (run.enter lib coins ?_ ?_ ?_) lib coins (k := 0) ?_
    (leads_verifyEmpty (S := S) (back := 0x7a5d37#64) (base := sp + 248#64) parts ?_ ?_ ?_ ?_
      (lists.same ?_)) ?_ ?_ ?_ with [q₁, g₁, heap] result
  · refine leads_ready run.now (by xhold_stores) (by simp only [readMemory, Canonical]; decide)
      run.high ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ (fun r mem => ⟨r, List.mem_append_right _ (kept r mem), .refl⟩) (by omega)
      (Nat.zero_le _) ⟨fun r mem => ?_, trivial⟩
    · simp only [↓readPut, readKnown, BitVec.add_assoc, addLiterals]
      region
    · simpa only [↓readPut, readKnown, Forward] using forward
    · simpa only [↓readPut, readKnown] using low_zero
    · simpa only [↓readPut, readKnown] using high_zero
    · simp only [↓readPut, readKnown]
    · simpa only [↓readPut, readKnown] using thread
    · simp only [↓readPut, readKnown, addLiterals]
      exact List.forall_mem_singleton.mpr ⟨(sp, 256),
        .tail _ (.tail _ (.tail _ (.head _))), by region⟩
    · simp only [↓readPut, readKnown, addLiterals]
      exact List.forall_mem_singleton.mpr ⟨(sp, 256),
        List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))), by region⟩
    · exact fun x hit other => run.clear r (kept r mem) _ (.tail _ (.tail _ (.tail _ (.head _)))) x
        other ((show Part (sp + 8#64, 48) (sp, 256) by region) x hit)
  · exact fun r mem => same_off (w := [(sp, 256), (sp + 256#64, 32)]) (by xhold_stores)
      fun u at_ => run.clear r (kept r mem) u (.tail _ (.tail _ (.tail _ at_)))
  · exact fun q₂ heap spares _ => ⟨run.index.lock.same (by region), by
      simp only [readMemory]
      exact run.index.free⟩
  have empty (r : Word × Nat) (void : r.2 = 0) : Part r (sp, 256) := fun x hit => by
    unfold Hits at hit
    omega
  have void (a : Word) (r : Word × Nat) : Apart (a, 0) r := fun x hit => by
    unfold Hits at hit
    omega
  have own (a : Word) (even : a.toNat % 8 = 0) : Owned (reads G.p) (writes G.p) 8 (a, 0) :=
    ⟨⟨even, a.isLt.le, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩,
      a.isLt.le, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  have site : SwitchSite G S (H.inner sp b m) g (noPlace D L 0#64 0#64).toVerifyPlace :=
    ⟨store, cache, cache', high, frame, spill, own _ rfl, own _ rfl, own _ rfl,
      Nat.zero_le _, Nat.zero_le _, lists, kept⟩
  have stays (a : Word) (part : Part (a, 8) (sp, 256) ∨ Part (a, 8) (sp + 256#64, 32))
      (off : Apart (a, 8) (holdArgs sp)) :
      readLE heap a 8 = readLE (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
        (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m (sp + 248#64) base) (sp + 264#64) H.b)
          (sp + 272#64) D) (sp + 280#64) L) sp 8019255#64) a 8 := by
    refine Same.read (n := 8) (r := (a, 8)) (fun x hit => ?_) .refl
    have out : Outside [holdArgs sp] x :=
      outside_iff.mpr (List.forall_mem_singleton.mpr fun other => off x hit other)
    rcases part with part | part
    · exact spares _ (.head _) x (part x hit) out
    · exact spares _ (.tail _ (.head _)) x (part x hit) out
  replace run := run.cover (f' := switchFrame sp (noPlace D L 0#64 0#64).toVerifyPlace)
    (fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, .head _, empty _ rfl⟩
      · exact ⟨_, .head _, empty _ rfl⟩
      · exact ⟨_, .head _, empty _ rfl⟩
      · exact ⟨_, .head _, .refl⟩
      · exact ⟨_, .tail _ (.head _), .refl⟩) (.cons (fun r _ => void _ r)
      (.cons (fun r _ => void _ r) (.cons (fun r _ => void _ r) (by
        have := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
          run.apart).2).2
        exact this.2))))
  refine ((leads_switchView (H := H.inner sp b m) (J := (noPlace D L 0#64 0#64).toVerifyPlace)
    (back := back) (base := base) rt lib coins types views starts (by omega) site (by
      obtain ⟨one, two, three, four, five, six, seven, eight, nine, ten⟩ := result
      exact ⟨one, two, three, four, five, six, seven, eight, nine, ten⟩) run
    ((stays _ (.inr (by region)) (by region)).trans (by simp only [readMemory, link]))
    ((stays _ (.inl (by region)) (by region)).trans (by simp only [readMemory]))
    ((stays _ (.inr (by region)) (by region)).trans (by simp only [readMemory]))
    ((stays _ (.inr (by region)) (by region)).trans (by simp only [readMemory]))
    ((stays _ (.inr (by region)) (by region)).trans (by simp only [readMemory])) tip settled
    (by omega)).frozen G.keep).bind ?_
  clear run
  rintro ⟨at₁, q₂, g₂, heap₂, fs₂⟩ ⟨⟨here₁, tls₁, cs, p, head, slots, run, -⟩, frozen⟩
  dsimp only at here₁ tls₁ head slots run frozen
  x_transport frozen
  subst here₁ tls₁
  refine ((leads_switchNoFork (H := H.inner sp b m) lib coins starts site slots run rfl head).frozen
    G.keep).bind ?_
  clear run slots head
  rintro ⟨at₁, q₂, g₂, heap₂, fs₂⟩ ⟨⟨here₁, tls₁, head, run, slots, slot⟩, frozen⟩
  dsimp only at here₁ tls₁ head slots run slot frozen
  x_transport frozen
  subst here₁ tls₁
  obtain ⟨y, a, eq⟩ := List.exists_cons_of_ne_nil run.index.some
  have old := run.index.view.chain
  rw [eq] at old
  refine (leads_switchDone (H := H.inner sp b m) (y₃ := y) rt lib coins types' logs logger starts
    (by omega) site slots run head slot (fun no => absurd rfl no) old (by rw [eq]; rfl) low
      (by omega)).mono ?_
  rintro out ⟨here, tls, r₀, r₃, r₅, regs, q', run⟩
  refine ⟨here, tls, r₀, r₃, r₅, fun r mem => run.quiet r (List.mem_append_left _ mem), cs, ?_⟩
  have same : Keeps savedGo out.regs q := by
    intro i mem
    simp only [savedGo, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact r₅.trans saved.symm
    · exact regs.thread.trans was.regs.thread.symm
    · exact regs.low.trans was.regs.low.symm
    · exact regs.high.trans was.regs.high.symm
  have top : out.regs 4 = q 4 + 8#64 := by
    rw [regs.top, was.regs.top, at_, BitVec.add_assoc]
    rfl
  refine was.leave (g := []) ((run.forget (c' := { c with view := none, inputs := none }) coins rfl
    rfl (fun _ _ _ => id) (fun _ _ => id) (.inr ⟨rfl, rfl⟩) rfl rfl).less (.refl _)
      (fun r mem => ⟨r, mem, .refl⟩) (by omega)) ?_ cover (List.nil_sublist _)
        (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) top same regs.forward
  exact List.forall_mem_singleton.mpr (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

end BtcLean.Impl.ISA.X86.Chain
