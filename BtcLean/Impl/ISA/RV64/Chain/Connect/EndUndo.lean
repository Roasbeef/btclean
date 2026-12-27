import BtcLean.Impl.ISA.RV64.Chain.Connect.EndVector
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndVerify
import BtcLean.Impl.ISA.RV64.Chain.Connect.StoreCalls

/-!
# `ConnectBlock` writes the undo data

Checked claims:

* `endUndo`: the function calls the block manager with the undo data of the loop. If the write
  fails, it goes to the return of its memory with the answer false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u w : Nat → Word} {a cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' F'' T : List (Word × Nat)} {coins coins' : UtxoSet} {fees spent k len : Nat}
  {m mid heap out : Memory} {o : RunOwn} {site : ConnectSite B K r pow s b e rest n c t F m}
  {x y : Option Hash256} {post : State → Prop}


/-- The function has written the undo data. -/
def AtWritten (site : ConnectSite B K r pow s b e rest n c t F m) (q : Nat → Word) (out : Memory) :
    Prop :=
  q 19 = r 10 ∧ AtCleanup site 1#64 q out ∧ BlockReady p H pow b (r 11) (r 12) c out

/-- The block and the state after a call that may change the state. The state has no verdict
again. -/
theorem BlockReady.again {v : Word} (h : BlockReady p H pow b v a c heap) (same : Frozen p heap out)
    (flags : Copy heap out (v + 104#64) (v + 104#64) 3) (taken : H.Owned out (v + 104#64) 3)
    (state : FreshState p H a out) : BlockReady p H pow b v a c out := by
  refine h.renew same
    ⟨h.passed.own, taken_part taken (by region), fun set => h.passed.value ?_⟩
    ⟨h.rooted.own, taken_part taken (by region), fun set => h.rooted.value ?_⟩ state
  · rwa [read_copied (copy_head flags (k := 1) (by decide))] at set
  · have : Copy heap out (v + 106#64) (v + 106#64) 1 := by
      have := copy_slice (o := 2) (k := 1) flags (by decide)
      rwa [BitVec.add_assoc] at this
    rwa [read_copied this] at set

set_option maxRecDepth 65536 in
/-- The function writes the undo data to a file. -/
theorem endUndo {total : Nat} {fails : Prop}
    (store : StoreTools B lib (readLE m (r 10 + 72#64) 8) e.1 m fails)
    (regs : EarlyRegs r u) (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + V.cost ≤ total)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (ready : BlockReady p H pow b (r 11) (r 12) c heap) (u18 : u 18 = 0#64) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 8814#64, u, heap⟩ fun v =>
      EndAt site lib cell none coins (spent + V.cost) o len 4054#64 (fun q out =>
          AtCleanup site 0#64 q out ∧ readLE out (r 12) 4 = 2#64 ∧ fails) v ∨
        EndAt site lib cell none coins (spent + V.cost) o len 8860#64 (AtWritten site) v := by
  have stack := site.stack
  have u2 := regs.u2
  have u26 := regs.u26
  have object := now.saved.object
  have state := now.saved.state
  have pointer := site.files.first now.memory.over.same 8 (by decide)
  obtain ⟨files, filesFixed⟩ := site.files
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 8852#64 := by subst regs'; rfl
  have w10 : w 10 = readLE m (r 10 + 72#64) 8 := by subst regs'; rfl
  have w11 : w 11 = r 2 - 2224#64 := by
    subst regs'
    change 720#64 + (r 2 + 18446744073709548672#64) = r 2 - 2224#64
    bv_decide
  have w12 : w 12 = r 12 := by subst regs'; rfl
  have w13 : w 13 = r 13 := by subst regs'; rfl
  have w18 : w 18 = 0#64 := by subst regs'; rv_fact
  have w19 : w 19 = r 10 := by subst regs'; rfl
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u18 u26
    rv_keeps)
  clear regs' u2 u18 u26 object state pointer files filesFixed
  have below : w 2 - 65536#64 = r 2 - 68656#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 68656#64, 65536) (connectStack r) := by region
  have over := now.memory.over
  have wide {z : Word × Nat} (mem : z ∈ connectOutside r n) :
      z ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
    .tail _ (List.mem_append_right _ mem)
  have marked : (r 13 + 84#64, 8) ∈ connectOutside r n := by simp
  have parts : ∀ q ∈ undoParts w, EndPlace r n q := by
    unfold undoParts
    rw [below, w12, w13]
    rv_each ⟨end_calls (by region), .inr ⟨_, verdict_outside, .refl⟩, .inr ⟨_, marked, .refl⟩⟩
  have clear_ := now.clear parts
  have call := store.undo (r := w) (coins := coins) (F := F') over.same (by rw [w1]; decide) w10
    (w13.trans site.tip) (by rw [below]; region) (by rw [w13]; exact site.status) (by
      unfold undoParts
      rw [below, w12, w13]
      rv_each ⟨⟨taken_part (over.mine _ (.head _)) low, fun f mem =>
          (over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right low⟩,
        ⟨over.mine _ (wide verdict_outside), fun f mem =>
          over.away _ (wide verdict_outside) f (List.mem_append_left _ mem)⟩,
        ⟨over.mine _ (wide marked), fun f mem =>
          over.away _ (wide marked) f (List.mem_append_left _ mem)⟩⟩) (by
      unfold undoParts
      rw [below, w12, w13]
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.Pairwise.nil]
      exact ⟨⟨((site.gaps _ verdict_outside).1.mono_right low).symm,
        ((site.gaps _ marked).1.mono_right low).symm⟩, site.mark.1.symm⟩)
    (by rw [w12]; exact ready.state) (by rw [w11]; exact now.undo) (by
      unfold undoParts
      rw [below, w11, w12, w13]
      have own := fun g (mem : g ∈ o.undoBlock :: undoOwn o.rows) =>
        now.owned_apart (undo_ranges mem)
      refine List.forall_mem_cons.mpr ⟨List.forall_mem_append.mpr ⟨fun f mem =>
        (over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right (by region), ?_⟩,
          fun g mem => List.forall_mem_append.mpr ⟨fun f inside =>
            over.gap g (undo_ranges mem) f inside, ?_⟩⟩
      · rv_each ⟨by region, (site.gaps _ verdict_outside).1.mono_right (by region),
          (site.gaps _ marked).1.mono_right (by region)⟩
      · rv_each ⟨(own g mem _ (.head _)).mono low, own g mem _ (wide verdict_outside),
          own g mem _ (wide marked)⟩) over.view (over.room all few)
  refine leads_handed call now.saved.host.keep ?_
  unfold undoParts at parts ⊢
  rw [below, w12, w13] at parts
  rw [w1, w12, below, w13]
  rintro q out top kept - ⟨step, ⟨F'', grown, view⟩, answer⟩ still
  have off {z : Word × Nat} (mem : z ∈ connectOutside r n) (apart : Apart (r 12, 72) z)
      (gap : Apart (r 13 + 84#64, 8) z) :
      ∀ f ∈ F' ++ [(r 2 - 68656#64, 65536), (r 12, 72), (r 13 + 84#64, 8)], Apart f z := by
    refine List.forall_mem_append.mpr ⟨fun f hit =>
      over.away z (wide mem) f (List.mem_append_left _ hit), ?_⟩
    rv_each ⟨(site.gaps z mem).1.symm.mono low, apart, gap⟩
  have flagsOff := off flags_outside ready.flagState site.mark.2
  have flags := step.copy (over.mine _ (wide flags_outside)) flagsOff
  have flagsTaken := step.owned (over.mine _ (wide flags_outside)) fun f hit =>
    flagsOff f (List.mem_append_left _ hit)
  have again := ready.again still flags flagsTaken
  replace now := now.step (y := none) step still grown view parts (by simp)
  have q18 := (kept 18 (by decide)).trans w18
  have q19 := (kept 19 (by decide)).trans w19
  replace regs := regs.after (w := q) (by rv_keeps)
  clear call w1 w10 w11 w12 w13 w18 w19 below kept top step grown view still over off flagsOff
    flags flagsTaken ready low marked wide clear_
  have u2 := regs.u2
  have code' := connectWrites_loaded (now.saved.code .connectBlock)
  rv_run code' 54 58
  refine leads_pause (known := fun last => Changes [(r 2 - 3080#64, 8)] out last ∧
    readLE last (r 2 - 3080#64) 8 = q 10) ⟨by region, by rv_fact⟩ ?_
  rintro last ⟨stores, value⟩
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have local_ : ∃ z ∈ connectScratch r, Part (r 2 - 3080#64, 8) z :=
    ⟨_, .tail _ (.head _), by region⟩
  clear code'
  rcases answer with ⟨q10, state⟩ | ⟨failed, q10, mode⟩
  · obtain ⟨now, ready⟩ := now.fresh (again state) stores still
      (List.forall_mem_singleton.mpr (.inl local_))
    rw [q10, ite_eq_right (by decide)]
    exact .done (.inr ⟨rfl, regs.after (by clear u2 q18 q19 q10; rv_keeps),
      ⟨q19, ⟨q18, value.trans q10⟩, ready⟩, F'', now⟩)
  · have copy : Copy out last (r 12) (r 12) 4 := changes_copy stores
      (List.forall_mem_singleton.mpr (((site.gaps _ verdict_outside).1.symm.mono
        (by region)).mono_right (.head (by decide))))
    replace now := now.stores stores still (List.forall_mem_singleton.mpr (.inl local_))
    have code' := connectWrites_loaded (now.saved.code .connectBlock)
    rw [q10, ite_eq_left rfl]
    rv_run code'
    exact .done (.inl ⟨rfl, regs.after (by clear u2 q18 q19 q10; rv_keeps),
      ⟨⟨by rv_fact, value.trans q10⟩, (read_copied copy).trans mode, failed⟩, F'', now⟩)

end BtcLean.Impl.ISA.RV64.Chain
