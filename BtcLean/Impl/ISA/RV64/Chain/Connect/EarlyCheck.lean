import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyBench
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyFrame
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyHash
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.RejectedSince

/-!
# `ConnectBlock` calls `CheckBlock`

Checked claims:

* `connectClock`: the function has seen that there are no worker threads and reads the clock.
* `connectCheck`: the function goes to the rejection of the block when `CheckBlock` fails, and to
  the comparison with the best block otherwise.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F : List (Word × Nat)} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- There are no worker threads. The function reads the clock. -/
theorem connectClock {F' : List (Word × Nat)} (tools : EarlyTools B lib m)
    (site : ConnectSite B K r pow s b e rest n c t F m) (regs : EarlyRegs r u)
    (hash : HashShown r b heap) (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (now : EarlyState V lib cell r K (connectOutside r n) F m s.utxos 0 F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 164#64, u, heap⟩
      (EarlyAt V lib cell r K (connectOutside r n) F m s.utxos 186#64 0 [] fun u heap =>
        (u 18 = r 10 ∧ u 21 = u 22) ∧ HashShown r b heap ∧
          BlockReady p H pow b (r 11) (r 12) c heap) := by
  have stack := site.stack
  have object := now.saved.object
  obtain ⟨manager, managerFixed⟩ := site.manager
  have pointer : readLE heap (r 10 + 80#64) 8 = n := by
    have := site.pointer
    have := fixed_copy now.over.same managerFixed
    rv_fact
  have node := site.node.frozen now.over.same
  obtain ⟨threads, -⟩ := node.threads
  have alone := node.alone
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectOpens_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 186#64 := by subst regs'; rfl
  have w18 : w 18 = r 10 := by subst regs'; rv_fact
  have idle : w 21 = w 22 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2
    rv_keeps)
  clear regs'
  refine leads_earlyBench .now tools site regs now ready (by rw [w1]; decide) trivial ?_
  rintro q out regs kept - stores still now ready
  rw [w1]
  refine .done ⟨rfl, regs, ⟨⟨(kept 18 (by decide)).trans w18, ?_⟩, ⟨?_, ?_⟩, ready⟩, F', now⟩
  · exact (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  · refine hash.1.copied ?_
    rw [Hash256.bytes, Hash256.length_val]
    exact changes_copy stores (by simpa using by region)
  · have := hash.2
    rv_fact

/-- What `ConnectBlock` asks from `CheckBlock`: the same bit asks for the proof of work and for the
merkle root. The bit is not set when the function only tests a block. -/
abbrev checkAsk (r : Nat → Word) : Nat → Word := fun _ => r 15 ^^^ 1#64

set_option maxRecDepth 65536 in
/-- The function calls `CheckBlock`. -/
theorem connectCheck {F' : List (Word × Nat)} {total : Nat} (tools : EarlyTools B lib m)
    (site : ConnectSite B K r pow s b e rest n c t F m) (regs : EarlyRegs r u)
    (u18 : u 18 = r 10) (idle : u 21 = u 22)
    (hash : HashShown r b heap) (ready : BlockReady p H pow b (r 11) (r 12) c heap)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : CheckBlock.checkCost b ≤ total)
    (now : EarlyState V lib cell r K (connectOutside r n) F m s.utxos 0 F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 186#64, u, heap⟩ fun t =>
      EarlyAt V lib cell r K (connectOutside r n) F m s.utxos 408#64 (CheckBlock.checkCost b) []
          (fun u heap => u 21 = u 22 ∧ EarlyFrame r c b.header.hash heap ∧
            BlockReady p H pow b (r 11) (r 12) c heap) t ∧
          CheckBlock.Wanted pow b (checkAsk r) ∨
        ∃ code mid, CheckBlock.Blamed pow b (checkAsk r) code ∧
          EarlyAt V lib cell r K (connectOutside r n) F m s.utxos 224#64 (CheckBlock.checkCost b)
            [] (fun u heap => u 18 = r 10 ∧ u 19 = r 12 ∧ HashShown r b heap ∧
              RejectedState p H (r 12) code mid heap) t := by
  have stack := site.stack
  have object := now.saved.object
  have just := now.saved.just
  have state := now.saved.state
  obtain ⟨manager, managerFixed⟩ := site.manager
  have pointer : readLE heap (r 10 + 80#64) 8 = n := by
    have := site.pointer
    have := fixed_copy now.over.same managerFixed
    rv_fact
  have node := site.node.frozen now.over.same
  obtain ⟨chain, -⟩ := node.chain
  have params := node.params
  obtain ⟨u2, -, u24, -, -⟩ := id regs
  have code' := connectOpens_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 3024#64, 16)] heap mid ∧
    readLE mid (r 2 - 3024#64) 8 = c) ⟨by region, by rv_fact⟩ ?_
  rintro mid ⟨stores, param⟩
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 220#64 := by subst regs'; rfl
  have w10 : w 10 = r 11 := by subst regs'; rv_fact
  have w11 : w 11 = r 12 := by subst regs'; rv_fact
  have w12 : w 12 = c := by subst regs'; rv_fact
  have w13 : w 13 = r 15 ^^^ 1#64 := by subst regs'; rv_fact
  have w14 : w 14 = r 15 ^^^ 1#64 := by subst regs'; rv_fact
  have w18 : w 18 = r 10 := by subst regs'; rv_fact
  have w19 : w 19 = r 12 := by subst regs'; rv_fact
  replace idle : w 21 = w 22 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u18 u24
    rv_keeps)
  clear regs'
  have still := changes_frozen (p := p) stores (by simpa using by region)
  replace hash : HashShown r b mid := ⟨hash.1.copied (by
    rw [Hash256.bytes, Hash256.length_val]
    exact changes_copy stores (by simpa using by region)), by have := hash.2; rv_fact⟩
  replace ⟨now, ready⟩ := site.stores now ready stores still (by
    simpa using early_locals (by region))
  clear object just state manager managerFixed pointer node chain params u2 u24 u18 stores still
  have flags : (r 11 + 104#64, 3) ∈ connectOutside r n := by simp
  have verdict : (r 12, 72) ∈ connectOutside r n := by simp
  have below : w 2 - 16752#64 = r 2 - 19872#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have part : Part (r 2 - 19872#64, 16752) (connectStack r) := by region
  have call := leads_checkBlock (r := w) now.saved.host now.saved.headerCode tools.check
    (BlockReady.site (by rwa [w10, w11, w12]) (by rw [w1]; decide) (by rw [below]; region)
      (by rw [below]; exact taken_part (now.over.mine _ (.head _)) part)
      (by rw [below, w10]; exact ((site.gaps _ flags).1.symm).mono part)
      (by rw [below, w11]; exact ((site.gaps _ verdict).1.symm).mono part))
    ((now.over.room all ((Nat.zero_add _).trans_le few)).imp fun _ => V.room_heap)
  refine leads_handed call now.saved.host.keep ?_
  rintro q out top kept - ⟨step, ⟨passed, rooted⟩, answer⟩ still
  rw [w1]
  simp only [CheckBlock.touched, CheckBlock.early, CheckBlock.ranges, w10, w11, below] at step
  rw [w10] at passed rooted
  have before := now
  obtain ⟨through, now⟩ := now.beside step still (by
    rv_each ⟨early_outside flags (.head (by decide)),
      early_outside flags (show Part (r 11 + 106#64, 1) (r 11 + 104#64, 3) by region),
      early_outside verdict .refl, early_calls (by region)⟩)
  have copy {z : Word × Nat} (part : Part z (connectStack r))
      (gap : Apart (r 2 - 19872#64, 16752) z) : Copy mid out z.1 z.1 z.2 :=
    before.copy through part (by
      rv_each ⟨.inr ⟨_, flags, .head (by decide)⟩,
        .inr ⟨_, flags, show Part (r 11 + 106#64, 1) (r 11 + 104#64, 3) by region⟩,
        .inr ⟨_, verdict, .refl⟩, .inl gap⟩)
  replace param : readLE out (r 2 - 3024#64) 8 = c := by
    rw [read_copied (copy (z := (r 2 - 3024#64, 8)) (by region) (by region)), param]
  replace hash : HashShown r b out := by
    refine ⟨hash.1.copied ?_, ?_⟩
    · rw [Hash256.bytes, Hash256.length_val]
      exact copy (z := (r 2 - 2104#64, 32)) (by region) (by region)
    · rw [read_copied (copy (z := (r 2 - 3008#64, 8)) (by region) (by region)), hash.2]
  have q18 : q 18 = r 10 := (kept 18 (by decide)).trans w18
  have q19 : q 19 = r 12 := (kept 19 (by decide)).trans w19
  replace idle : q 21 = q 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  replace regs := regs.after (w := q) (by rv_keeps)
  replace answer :
      CheckBlock.Wanted pow b (checkAsk r) ∧ q 10 = 1#64 ∧ FreshState p H (r 12) out ∨
      ∃ code, CheckBlock.Blamed pow b (checkAsk r) code ∧ q 10 = 0#64 ∧
        RejectedState p H (r 12) code mid out := by
    simpa only [CheckBlock.Wanted, CheckBlock.Blamed, w11, w13, w14] using answer
  clear call w1 w10 w11 w12 w13 w14 w18 w19 below kept top part copy step before through
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectOpens_loaded (now.saved.code .connectBlock)
  rcases answer with ⟨wanted, q10, fresh⟩ | ⟨code, blamed, q10, rejected⟩
  · replace ready := ready.renew still passed rooted fresh
    rw [Nat.zero_add] at now
    rv_run code'
    refine leads_pause (known := fun fin => Changes [(r 2 - 3080#64, 8)] out fin ∧
      readLE fin (r 2 - 3080#64) 8 = 1#64) ⟨by region, by rv_fact⟩ ?_
    rintro fin ⟨stores, result⟩
    replace ⟨now, ready⟩ := site.stores now ready stores
      (changes_frozen stores (by simpa using by region)) (by simpa using early_slots (by region))
    refine .done (.inl ⟨⟨rfl, regs, ⟨idle, ⟨hash.1.copied ?_, ?_, by rv_fact, result⟩, ready⟩,
      F', now⟩, wanted⟩)
    · rw [Hash256.bytes, Hash256.length_val]
      exact changes_copy stores (by simpa using by region)
    · have := hash.2
      rv_fact
  · rv_run code'
    refine leads_pause (known := fun fin => Changes [(r 2 - 3080#64, 8)] out fin) (by region) ?_
    intro fin stores
    have own := now.over.mine (r 12, 72) (.tail _ (List.mem_append_right _ verdict))
    have away := (site.gaps _ verdict).1
    have still := changes_frozen (p := p) stores (by simpa using by region)
    have frame := taken_part (now.over.mine _ (.head _))
      (show Part (r 2 - 3080#64, 8) (connectStack r) by region)
    obtain ⟨-, now⟩ := now.stores stores still (by simpa using early_slots (by region))
    rw [Nat.zero_add] at now
    refine .done (.inr ⟨code, mid, blamed, rfl, regs, ⟨q18, q19, ⟨hash.1.copied ?_, ?_⟩, ?_⟩, F',
      now⟩)
    · rw [Hash256.bytes, Hash256.length_val]
      exact changes_copy stores (by simpa using by region)
    · have := hash.2
      rv_fact
    · refine rejected.since (Since.changes stores (by simpa using frame)) own ?_
      simpa using away.symm.mono (show Part (r 2 - 3080#64, 8) (connectStack r) by region)

end BtcLean.Impl.ISA.RV64.Chain
