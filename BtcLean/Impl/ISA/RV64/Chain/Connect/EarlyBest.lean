import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyFrame
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyOpen
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyTools
import BtcLean.Impl.ISA.RV64.Chain.Connect.EntryHash
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# The best block of the view at the start of `ConnectBlock`

The function asserts that the view belongs to the block before the new one.

Checked claims:

* `connectPrevious`: the function computes the hash of the block before.
* `connectBest`: the view belongs to this block, so the assertion holds.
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
  {F F' : List (Word × Nat)} {x : Option Hash256} {spent : Nat} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function computes the hash of the block before the new one. -/
theorem connectPrevious {site : ConnectSite B K r pow s b e rest n c t F m} (regs : EarlyRegs r u)
    (idle : u 21 = u 22) (frame : EarlyFrame r c b.header.hash heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 408#64, u, heap⟩
      (EarlyAt site lib cell x 426#64 spent [] fun u heap =>
        (u 21 = u 22 ∧ u 8 = r 2 - 2072#64) ∧ EarlyFrame r c b.header.hash heap ∧
          ∀ h ∈ s.headers.head?, Spells (r 2 - 2072#64) h.hash.bytes heap) := by
  have stack := site.stack
  obtain ⟨entry, below⟩ := site.branch.frozen now.state.over.same
  have link := entry.previous
  obtain ⟨links, -⟩ := entry.links
  rw [← site.tip] at links link
  obtain ⟨f, fs, eq⟩ := List.exists_cons_of_ne_nil site.some
  rw [eq] at below link
  have live : f.1 ≠ 0#64 := now.state.saved.host.live (by have := below.1.links.1; region)
  obtain ⟨h, pointer, text⟩ := below.1.hash
  obtain ⟨first, -⟩ := below.1.links
  replace link : readLE heap (r 13 + 8#64) 8 = f.1 := link
  obtain ⟨u2, -, -, u26, -⟩ := id regs
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_branch (fun zero => absurd zero live) fun _ => ?_
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 426#64 := by subst regs'; rfl
  have w8 : w 8 = r 2 - 2072#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 2072#64 := by subst regs'; rv_fact
  have w11 : w 11 = h := by subst regs'; rv_fact
  replace idle : w 21 = w 22 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u26
    rv_keeps)
  clear regs'
  have below : w 2 - 4144#64 = r 2 - 7264#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_entryHash (r := w) now.state.saved.host now.state.saved.links
    (by rw [w1]; decide) (by rw [below]; region) (w11 ▸ text)
    (by rw [Hash256.bytes, Hash256.length_val]) (by rw [w10]; region) (by rw [below, w10]; region)
  refine leads_after call now.state.saved.host.keep ?_
  rw [w1, w10, below]
  rintro q out top kept stores ⟨-, hash⟩ still
  have through := now.state.stores stores still (by
    rv_each ⟨early_locals (by region), early_calls (by region)⟩)
  replace regs := regs.after (w := q) (by rv_keeps)
  refine .done ⟨rfl, regs, ⟨⟨?_, (kept 8 (by decide)).trans w8⟩,
    frame.after now.state through.1 ?_, fun y mem => ?_⟩, F', now.stores stores still (by
      rv_each ⟨early_locals (by region), early_calls (by region)⟩)⟩
  · exact (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  · unfold earlyFrame
    rv_each ⟨.inl ⟨by region, by region, by region, by region⟩,
      .inl ⟨by region, by region, by region, by region⟩⟩
  · rw [← site.chain, eq] at mem
    obtain rfl : f.2 = y := by simpa using mem
    exact hash

/-- Two hashes with the same bytes have the same words. -/
private theorem same_word {y : Hash256} {a d : Word} (one : Spells a y.bytes heap)
    (two : Spells d y.bytes heap) (o : Nat) (fit : o + 8 ≤ 32) :
    readLE heap (a + BitVec.ofNat 64 o) 8 = readLE heap (d + BitVec.ofNat 64 o) 8 := by
  have size : y.bytes.length = 32 := y.length_val
  have copy : Copy heap heap a d 32 := fun i lt =>
    (one i (by omega)).trans (two i (by omega)).symm
  exact read_copied (copy_slice copy fit)

set_option maxRecDepth 65536 in
/-- The view belongs to the block before the new one. -/
theorem connectBest {total : Nat} (tools : EarlyTools B lib m)
    {site : ConnectSite B K r pow s b e rest n c t F m} (regs : EarlyRegs r u)
    (idle : u 21 = u 22) (u8 : u 8 = r 2 - 2072#64) (frame : EarlyFrame r c b.header.hash heap)
    (previous : ∀ h ∈ s.headers.head?, Spells (r 2 - 2072#64) h.hash.bytes heap)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + V.cost ≤ total)
    (now : EarlyOpen site lib cell (s.headers.head?.map BlockHeader.hash) spent F' [] heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 426#64, u, heap⟩
      (EarlyAt site lib cell none 634#64 (spent + V.cost) [] fun u heap =>
        u 21 = u 22 ∧ EarlyFrame r c b.header.hash heap) := by
  have stack := site.stack
  obtain ⟨f, fs, eq⟩ := List.exists_cons_of_ne_nil site.some
  have head : s.headers.head? = some f.2 := by rw [← site.chain, eq]; rfl
  rw [head] at previous now
  replace previous := previous _ rfl
  obtain ⟨table, tableShown, tableAt, entryShown, entry⟩ := B.virtual now.state.over.view
  obtain ⟨u2, u9, -, -, -⟩ := id regs
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 440#64 := by subst regs'; rfl
  have w8 : w 8 = r 2 - 2072#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 2 - 2040#64 := by subst regs'; rv_fact
  have w11 : w 11 = r 14 := by subst regs'; rv_fact
  replace idle : w 21 = w 22 := by subst regs'; rv_fact
  replace regs : EarlyRegs r w := regs.after (by
    subst regs'
    clear u2 u8 u9
    rv_keeps)
  clear regs' tableAt entryShown entry tableShown u2 u8 u9
  have below : w 2 - 65536#64 = r 2 - 68656#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have dst : Part (r 2 - 2040#64, 32) (connectStack r) := by region
  have low : Part (r 2 - 68656#64, 65536) (connectStack r) := by region
  have mine := now.state.over.mine _ (.head _)
  have away := now.state.over.away _ (.head _)
  have call := tools.best (r := w) (x := f.2.hash) (F := F') now.state.over.same
    (by rw [w1]; decide) (by rw [below]; region) (by rw [w10]; region)
    (by rw [below, w10]; region) (by
      rw [below, w10]
      rv_each ⟨⟨taken_part mine dst, fun f inside => (away f (List.mem_append_left _ inside)
        ).mono_right dst⟩, taken_part mine low, fun f inside =>
          (away f (List.mem_append_left _ inside)).mono_right low⟩)
    (w11 ▸ now.state.over.view) (w11 ▸ now.best _ rfl) (w11 ▸ now.state.over.room all few)
  refine leads_handed call now.state.saved.host.keep ?_
  rw [w1, w10, w11, below]
  rintro q out top kept - ⟨step, ⟨F'', grown, view⟩, -, hash⟩ still
  have parts : ∀ z ∈ [(r 2 - 2040#64, 32), (r 2 - 68656#64, 65536)],
      Early r [(n + 1696#64, 64)] z := by
    rv_each ⟨early_locals (by region), early_calls (by region)⟩
  replace frame : EarlyFrame r c b.header.hash out := frame.after now.state step (by
    unfold earlyFrame
    rv_each ⟨.inl ⟨by region, by region, by region, by region⟩,
      .inl ⟨by region, by region, by region, by region⟩⟩)
  replace previous : Spells (r 2 - 2072#64) f.2.hash.bytes out := previous.copied (by
    rw [Hash256.bytes, Hash256.length_val]
    refine now.state.copy (q := (r 2 - 2072#64, 32)) step (by region) ?_
    rv_each ⟨.inl (by region), .inl (by region)⟩)
  replace now := now.call step still grown view parts
  replace idle : q 21 = q 22 :=
    (kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm)
  have q8 := (kept 8 (by decide)).trans w8
  replace regs := regs.after (w := q) (by rv_keeps)
  clear call w1 w8 w10 w11 below kept top parts step grown view still mine away dst low
  have one : readLE out (r 2 - 2072#64) 8 = readLE out (r 2 - 2040#64) 8 := by
    simpa using same_word previous hash 0 (by decide)
  have two : readLE out (r 2 - 2064#64) 8 = readLE out (r 2 - 2032#64) 8 := by
    have := same_word previous hash 8 (by decide)
    rv_fact
  have three : readLE out (r 2 - 2056#64) 8 = readLE out (r 2 - 2024#64) 8 := by
    have := same_word previous hash 16 (by decide)
    rv_fact
  have four : readLE out (r 2 - 2048#64) 8 = readLE out (r 2 - 2016#64) 8 := by
    have := same_word previous hash 24 (by decide)
    rv_fact
  have finish (w : Nat → Word) (kept : Keeps [2, 3, 4, 9, 21, 22, 24, 26] w q) :
      Leads p lib ⟨coreRV64ConnectBlockBase + 634#64, w, out⟩ (EarlyAt site lib cell none 634#64
        (spent + V.cost) [] fun u heap => u 21 = u 22 ∧ EarlyFrame r c b.header.hash heap) :=
    .done ⟨rfl, regs.after fun k mem => kept k (by revert k; decide),
      ⟨(kept 21 (by decide)).trans (idle.trans (kept 22 (by decide)).symm), frame⟩, F'', now⟩
  obtain ⟨u2, -, -, -, -⟩ := id regs
  have code' := connectBests_loaded (now.state.saved.code .connectBlock)
  rv_run code' 226
  rv_run code' 226
  rv_run code' 226
  rv_run code' 226
  refine name_regs fun w regs' => finish w ?_
  subst regs'
  clear u2 q8
  rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
