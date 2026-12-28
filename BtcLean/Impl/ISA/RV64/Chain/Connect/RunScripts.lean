import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunDrop
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunRefused
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunScripted
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSite

/-!
# The scripts in the loop of `ConnectBlock`

Checked claims:

* `runScripts`: the function calls `CheckInputScripts`. It goes on exactly when all scripts pass.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext InputScriptsPass)
open BtcLean.Script (scriptCheck)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {o : RunOwn} {used len i fees cost total : Nat}
  {txs : List Tx} {tx : Tx} {spends : List Coin} {e : Word × BlockHeader} {rest : Branch}
  {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The check of the scripts. -/
theorem runScripts (cover : lib.Covers (heapLibrary H)) (checks : ChecksScripts V K lib C.flags m)
    (site : RunSite p lib r C txs e rest b m) (fit : TxFit tx) (object : TxAt p a tx heap)
    (plain : ¬tx.Coinbase) (found : tx.inputCoins? coins = some spends)
    (covers : K.covers tx spends) (place : readLE m (r 10 + 80#64) 8 + 2656#64 = K.place)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : used + K.need tx spends ≤ total)
    (at_ : o.spent.length = i) (lt : i < o.count)
    (now : RunState V lib cell r C K F m a i cost fees coins used F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2340#64, u, heap⟩ fun t =>
      RunRefused V lib cell r C K F m total t ∧
          ¬InputScriptsPass (scriptCheck C.flags) spends tx ∨
        InputScriptsPass (scriptCheck C.flags) spends tx ∧
          t.pc = coreRV64ConnectBlockBase + 2476#64 ∧ ∃ F'' G w, Keeps lateKept t.regs w ∧
            RunState V lib cell r C K F m a i cost fees coins (used + K.need tx spends) F''
              { o with spent := o.spent ++ [G] } len w t.mem := by
  have stack := site.stack
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have flag := now.saved.checks
  have slot1 := now.saved.object
  have slot2 := now.saved.data
  have slot3 := now.saved.work
  have slot4 := now.saved.mask
  have slot5 := now.saved.just
  obtain ⟨managerShown, managerFixed⟩ := site.manager
  have code' := connectSpends_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid =>
    Changes [(r 2 - 2152#64, 24), (r 2 - 496#64, 72)] heap mid ∧ TxAt p a tx mid ∧
      readLE mid (r 2 - 496#64) 8 = 0#64 ∧
      readLE mid (r 2 - 496#64 + 8#64) 8 = r 2 - 496#64 + 24#64 ∧
      readLE mid (r 2 - 496#64 + 40#64) 8 = r 2 - 496#64 + 56#64 ∧
      readLE mid (r 2 - 496#64 + 16#64) 8 = 0#64 ∧ readLE mid (r 2 - 496#64 + 48#64) 8 = 0#64 ∧
      readLE mid (r 2 - 2152#64) 8 = 0#64 ∧ readLE mid (r 2 - 2144#64) 8 = 0#64)
    ⟨by region, object, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact⟩ ?_
  clear object code' flag slot1 slot2 slot3 slot4 slot5
  rintro mid ⟨stores, object, word, reason, message, first, second, none1, none2⟩
  refine name_regs fun q regs' => ?_
  have still := changes_frozen (p := p) stores (by simpa using ⟨by region, by region⟩)
  replace now := now.stores (w := q) stores still (by
    rv_each ⟨scratch_objects (by region), scratch_objects (by region)⟩) (by
      subst regs'
      clear u2 u8 u9 u21 u24 u26 kept
      rv_keeps)
  have mine : H.Owned mid (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  have state : EmptyState p H (r 2 - 496#64) mid :=
    .built (by region) (taken_part mine (by region)) word reason message first second
  clear regs' word reason message first second stores still u2 u8 u9 u21 u24 u26 kept
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have slot1 := now.saved.object
  have slot2 := now.saved.data
  have slot3 := now.saved.work
  have slot4 := now.saved.mask
  have slot5 := now.saved.just
  replace place : readLE mid (r 10 + 80#64) 8 + 2656#64 = K.place := by
    rw [← place, read_copied (fixed_copy now.memory.over.same managerFixed)]
  have code' := connectScans_loaded (now.saved.code .connectBlock)
  rv_run code'
  rw [place, show BitVec.ofNat 64 i * 296#64 + o.data = o.next.1 by
    rw [BitVec.add_comm, ← BitVec.ofNat_mul, Nat.mul_comm, ← at_]]
  refine leads_pause (known := fun out => Changes [(r 2 - 3120#64, 8)] mid out ∧ TxAt p a tx out ∧
    readLE out (r 2 - 3120#64) 8 = 0#64 ∧ readLE out (r 2 - 2152#64) 8 = 0#64 ∧
      readLE out (r 2 - 2144#64) 8 = 0#64)
        ⟨by region, object, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  clear object code' slot1 slot2 slot3 slot4 slot5 none1 none2 place
  rintro heap ⟨stores, object, alone, none1, none2⟩
  have hashShown : Shown p.readable 1 (a + 57#64, 32) := by
    have := object.object.shown
    region
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4684#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have w10 : w 10 = a := by subst regs'; rv_fact
  have w11 : w 11 = r 2 - 496#64 := by subst regs'; rv_fact
  have w12 : w 12 = r 14 := by subst regs'; rv_fact
  have w13 : w 13 = flagArgument C.flags := by subst regs'; rv_fact
  have w14 : w 14 = r 15 := by subst regs'; rv_fact
  have w15 : w 15 = r 15 := by subst regs'; rv_fact
  have w16 : w 16 = o.next.1 := by subst regs'; rfl
  have w17 : w 17 = K.place := by subst regs'; rfl
  have copy : Copy mid heap (txState r) (txState r) 72 := changes_copy stores
    (List.forall_mem_singleton.mpr (show Apart _ (r 2 - 496#64, 72) by region))
  replace now := now.stores (w := w) stores (changes_frozen stores (by simpa using by region))
    (List.forall_mem_singleton.mpr (scratch_calls (by region))) (by
      subst regs'
      clear u2 u8 u9 u21 u24 u26 kept w2 w10 w11 w12 w13 w14 w15 w16 w17
      rv_keeps)
  clear regs' stores u2 u8 u9 u21 u24 u26 kept
  replace mine : H.Owned heap (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  replace state := state.copied copy (taken_part mine txState_part)
  have row := RunOwn.next_part (at_.symm ▸ lt)
  have dataMem : o.dataBlock ∈ o.ranges := .tail _ (.tail _ (.head _))
  have dataOff (q : Word × Nat) (mem : q ∈ connectStack r :: K.ranges) : Apart q o.next :=
    ((now.memory.over.away q mem _ (List.mem_append_right _ dataMem)).mono row).symm
  have fresh : Zeros heap o.next.1 296 := fun j small =>
    now.memory.fresh j (by omega)
  have same := now.memory.over.same
  have below : scriptStack w = (r 2 - 1051696#64, 1048592) := by
    rw [scriptStack, w2, BitVec.sub_sub]; rfl
  have ranges : scriptRanges K w = (r 2 - 1051696#64, 1048592) :: (r 2 - 496#64, 72) :: o.next ::
      K.ranges := by rw [scriptRanges, below, w11, w16]
  have calls : Part (r 2 - 1051696#64, 1048592) (connectStack r) := by region
  have call : ScriptSite (lib := lib) V K w C.flags tx coins spends F' heap := by
    refine ⟨by rw [w1]; decide, by rw [below]; region, ?_, ?_, ?_, ?_, w10 ▸ object, plain, fit,
      site.inverses.frozen same, site.built.frozen same, w11 ▸ state, w12 ▸ now.memory.over.view,
      found, w13, site.both, by rw [w14, w15]; exact ⟨site.option, rfl⟩, ?_, w16 ▸ fresh, w17,
      now.caches, covers, w2 ▸ alone, w12 ▸ now.memory.over.room all few⟩
    · rw [ranges]
      exact List.forall_mem_cons.mpr ⟨taken_part mine calls, List.forall_mem_cons.mpr
        ⟨taken_part mine txState_part, List.forall_mem_cons.mpr ⟨taken_part
          (now.memory.mine _ dataMem) row, fun q mem => now.memory.over.mine q (.tail _ mem)⟩⟩⟩
    · rw [ranges]
      have away (q : Word × Nat) (part : Part q (connectStack r)) (f : Word × Nat) (mem : f ∈ F') :
          Apart f q := (now.memory.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right
        part
      exact List.forall_mem_cons.mpr ⟨away _ calls, List.forall_mem_cons.mpr
        ⟨away _ txState_part, List.forall_mem_cons.mpr
          ⟨fun f mem => (now.memory.over.gap _ dataMem f mem).mono_right row, fun q mem f inside =>
            now.memory.over.away q (.tail _ mem) f (List.mem_append_left _ inside)⟩⟩⟩
    · rw [below, w11, w16]
      exact fun q mem => ⟨(now.off q mem).mono_right calls, (now.off q mem).mono_right txState_part,
        dataOff q (.tail _ mem)⟩
    · rw [below, w11, w16]
      exact ⟨by region, (dataOff _ (.head _)).mono calls, (dataOff _ (.head _)).mono txState_part⟩
    · rw [w16]
      exact RunOwn.next_own now.memory.dataOwn (at_.symm ▸ lt)
  refine leads_handed (checks same call) now.saved.host.keep ?_
  rw [w1, ranges, w16, w12, w11]
  rintro q out top saved - ⟨step, F'', G, grown, view, caches, outputs, new, verdict⟩ still
  have zero : Copy heap out (r 2 - 2152#64) (r 2 - 2152#64) 16 := by
    have part : Part (r 2 - 2152#64, 16) (connectStack r) := by region
    refine step.copy (taken_part mine part) (List.forall_mem_append.mpr ⟨fun f mem =>
      (now.memory.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right part, ?_⟩)
    exact List.forall_mem_cons.mpr ⟨by region, List.forall_mem_cons.mpr ⟨by region,
      List.forall_mem_cons.mpr ⟨((dataOff _ (.head _)).mono part).symm, fun q mem =>
        (now.off q mem).mono_right part⟩⟩⟩
  replace none1 : readLE out (r 2 - 2152#64) 8 = 0#64 := by rv_fact
  replace none2 : readLE out (r 2 - 2144#64) 8 = 0#64 := by rv_fact
  have owned : ∀ g ∈ (o.ranges ++ G) ++ connectStack r :: K.ranges,
      g ∈ F'' ++ G ∨ H.Owned heap g.1 g.2 ∧ ∀ f ∈ F', Apart f g := by
    rintro g mem
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact .inr ⟨now.memory.mine g mem, now.memory.over.gap g mem⟩
      · exact .inl (List.mem_append_right _ mem)
    · exact .inr ⟨now.memory.over.mine g mem, fun f inside =>
        now.memory.over.away g mem f (List.mem_append_left _ inside)⟩
  have before := now.memory.over.step.used
  have grownBefore := now.memory.over.grown
  replace now := now.scripted (at_.symm ▸ lt) step still grown view (List.forall_mem_cons.mpr
    ⟨.inr (.inl (scratch_calls .refl)), List.forall_mem_cons.mpr ⟨.inr (.inl (scratch_objects
      (by region))), List.forall_mem_cons.mpr ⟨.inl .refl, fun q mem => .inr (.inr ⟨q, mem,
        .refl⟩)⟩⟩⟩) caches outputs new (kept_call top saved)
  clear call step grown view outputs new caches zero dataOff fresh same below ranges calls row mine
    w1 w2 w10 w11 w12 w13 w14 w15 w16 w17 saved top alone state copy object still
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have queue := now.saved.queue
  have code' := connectScans_loaded (now.saved.code .connectBlock)
  rcases verdict with ⟨yes, pass, state⟩ | ⟨no, fails, m₁, still₁, refused⟩
  · rv_run code'
    rv_run code'
    refine name_regs fun w regs' => ?_
    have w18 : w 18 = 0#64 := by subst regs'; rv_fact
    have w21 : w 21 = 0#64 := by subst regs'; rv_fact
    have same : Keeps lateKept w q := by
      subst regs'
      clear w18 w21 u2 u8 u9 u21 u24 u26 kept
      rv_keeps
    refine (runClears cover site state same w18 w21 now).mono ?_
    rintro t ⟨at_, same, now⟩
    exact .inr ⟨pass, at_, F'', G, q, same, now⟩
  · rv_run code'
    clear u2 u8 u9 u21 u24 u26 kept
    refine .done (.inl ⟨⟨.scripts, rfl, a, i, cost, fees, coins, _, F'', _, len, few,
      now.turn (now.regs.after (by rv_keeps)), ⟨m₁, F'' ++ G, refused, fun g mem => ?_,
      fun x own out => still₁ x (before x own out) (outside_iff.mpr fun g mem =>
        outside_iff.mp (grownBefore x own out) g (List.mem_append_left _ mem))⟩,
      by
        refine (congrArg (fun z => Shown p.readable 1 (z + 57#64, 32)) (?_ : _ = a)).mpr hashShown
        exact now.regs.u8, by rv_fact, by rv_fact⟩, fails⟩)
    rw [RunOwn.ranges_spent] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (List.mem_append_left _ mem)
    · exact (owned g mem).imp_right fun own i lt =>
        still₁ _ (own.1 i lt) (outside_apart own.2 (hits_offset lt))

end BtcLean.Impl.ISA.RV64.Chain
