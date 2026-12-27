import BtcLean.Impl.ISA.RV64.Chain.Connect.CleanSpent
import BtcLean.Impl.ISA.RV64.Chain.Connect.CleanupRegs
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndBench
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndVector
import BtcLean.Impl.ISA.RV64.Chain.Connect.HandingRelease

/-!
# `ConnectBlock` returns its memory and returns

All exits of the function come here. It deletes the vector of heights, the spent outputs with their
scripts and the data for the script checks. It destroys the undo data, checks the guard of the
stack and returns. No block of the function stays behind.

Checked claims:

* `fresh_spent`: an object that the function has not filled holds no spent outputs.
* `cleanHeights`, `cleanData`, `cleanStorage`: the function returns the blocks of the heights and of
  the spent outputs, and the data for the script checks.
* `cleanReturn`: it destroys the undo data and returns with its value.
* `endCleanup`: from here the function returns its value, and the view and the objects of the caller
  stay the same. It returns only blocks of its own.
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


/-- A vector of spent outputs that the function has not filled is empty. -/
theorem fresh_spent {d : Word} {count j : Nat} (zeros : Zeros heap (d + BitVec.ofNat 64 (296 * len))
    (296 * (count - len))) (from_ : len ≤ j) (lt : j < count) (small : 296 * count < 2 ^ 64) :
    SpentOutputs p H (d + BitVec.ofNat 64 (296 * j + 264)) [] heap := by
  have zero (k : Nat) (le : k ≤ 16) :
      readLE heap (d + BitVec.ofNat 64 (296 * j + 264) + BitVec.ofNat 64 k) 8 = 0#64 := by
    refine read_zeros zeros (x := d) (o := BitVec.ofNat 64 (296 * j + 264 + k))
      (o' := BitVec.ofNat 64 (296 * len)) ?_ rfl ?_
    · change _ = d + BitVec.ofNat 64 (296 * j + 264 + k)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · have less : (BitVec.ofNat 64 (296 * j + 264 + k) - BitVec.ofNat 64 (296 * len)).toNat =
          296 * j + 264 + k - 296 * len := by
        rw [BitVec.toNat_sub_of_le, toNat_small (a := 296 * j + 264 + k) (by omega),
          toNat_small (a := 296 * len) (by omega)]
        rw [BitVec.le_def, toNat_small (a := 296 * j + 264 + k) (by omega),
          toNat_small (a := 296 * len) (by omega)]
        omega
      omega
  refine .inl ⟨rfl, ?_, zero 8 (by omega), zero 16 (by omega)⟩
  have := zero 0 (by omega)
  rwa [BitVec.add_zero] at this

/-- The block of the vector of heights, if it has one. -/
def heightGone (o : RunOwn) : List (Word × Nat) :=
  if o.heights = 0#64 then [] else [o.heightBlock]

/-- The block is that of the vector of heights. -/
theorem mem_heightGone {o : RunOwn} {g : Word × Nat} (mem : g ∈ heightGone o) :
    g = o.heightBlock ∧ o.heights ≠ 0#64 := by
  unfold heightGone at mem
  split at mem
  · simp at mem
  · exact ⟨List.mem_singleton.mp mem, ‹_›⟩

set_option maxRecDepth 65536 in
/-- The function deletes the vector of heights. -/
theorem cleanHeights (tools : EarlyTools B lib m) (regs : CleanupRegs r u)
    (now : EndOpen site lib cell x coins spent F' o len heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4054#64, u, heap⟩ fun out =>
      CleanupRegs r out.regs ∧ Freed H r heap (heightGone o) out.mem ∧
        out.pc = coreRV64ConnectBlockBase + 4088#64 := by
  have stack := site.stack
  have u2 := regs.u2
  have over := now.memory.over
  have vectors := now.memory.heights
  have first := vectors.first
  have edge := vectors.edge
  have code' := connectFrees_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · have empty : heightGone o = [] := ite_eq_left none
    rw [empty]
    exact .done ⟨regs.after (by clear u2; rv_keeps), .start, rfl⟩
  · have one : heightGone o = [o.heightBlock] := ite_eq_right some
    rw [one]
    rcases vectors.live with ⟨-, null⟩ | ⟨room, -, live⟩
    · exact absurd null some
    rv_run code'
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = coreRV64ConnectBlockBase + 4088#64 := by subst regs'; rfl
    have w10 : w 10 = o.heights := by subst regs'; rfl
    have w11 : w 11 = BitVec.ofNat 64 (4 * o.room) := by
      subst regs'
      change o.heights + BitVec.ofNat 64 (4 * o.room) - o.heights = _
      exact add_sub_cancel_word _ _
    replace regs : CleanupRegs r w := regs.after (by
      subst regs'
      clear u2
      rv_keeps)
    clear regs' u2
    have below : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
    have small := vectors.small
    unfold largeLimit at small
    have call := leads_delete (r := w) (n := 4 * o.room) tools.cover (by rw [w1]; decide)
      (by rw [below]; region) w11 (by omega) (w10 ▸ live)
    refine leads_handed call now.saved.host.keep ?_
    rw [w1, w10, below]
    rintro q out top saved - release still
    have away : Apart o.heightBlock (connectStack r) :=
      over.away _ (.head _) o.heightBlock (List.mem_append_right _ (.head _))
    have freed := Freed.start.freed (r := r) release still away (by omega)
    refine .done ⟨?_, freed, rfl⟩
    dsimp only
    exact regs.after (by rv_keeps)

/-- The function frees the spent outputs of all transactions. -/
theorem cleanData (tools : EarlyTools B lib m) (regs : CleanupRegs r u)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (freed : Freed H r heap (heightGone o) mid) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4088#64, u, mid⟩ fun out =>
      CleanRegs r out.regs o.data o.count o.count ∧
        Freed H r heap (heightGone o ++ o.spent.flatten) out.mem ∧
          out.pc = coreRV64ConnectBlockBase + 4198#64 := by
  have stack := site.stack
  have over := now.memory.over
  have some := now.memory.some
  have own := now.memory.dataOwn
  have fit := now.memory.dataFit
  have small : 296 * o.count < 2 ^ 64 := by
    have := own.read.1
    dsimp only at this
    omega
  let all := o.spent ++ List.replicate (o.count - o.spent.length) []
  have length : all.length = o.count := by
    simp only [all, List.length_append, List.length_replicate]
    omega
  have flat : all.flatten = o.spent.flatten := by
    have : (List.replicate (o.count - o.spent.length) ([] : List (Word × Nat))).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      exact fun _ mem => List.eq_of_mem_replicate mem
    rw [List.flatten_append, this, List.append_nil]
  have rows : SpentRows p H o.data all heap := by
    intro j lt
    rcases Nat.lt_or_ge j o.spent.length with less | more
    · rw [List.getElem_append_left less]
      exact now.memory.data j less
    · rw [List.getElem_append_right more, List.getElem_replicate]
      exact fresh_spent now.memory.fresh more (length ▸ lt) small
  have away (g : Word × Nat) (mem : g ∈ o.ranges) : Apart g (connectStack r) :=
    over.away _ (.head _) g (List.mem_append_right _ mem)
  have sub : (heightGone o ++ o.spent.flatten).Sublist o.ranges := by
    have one : (heightGone o).Sublist [o.heightBlock] := by
      unfold heightGone
      split
      · exact List.nil_sublist _
      · exact List.Sublist.refl _
    change (heightGone o ++ o.spent.flatten).Sublist ([o.heightBlock] ++ o.others)
    refine one.append ?_
    unfold RunOwn.others
    exact .cons _ (.cons _ (List.sublist_append_right ..))
  have dataRange : o.dataBlock ∈ o.ranges := RunOwn.mem_ranges.mpr (.inr (.inr (.inl rfl)))
  have gaps := now.memory.gaps
  have outside : ∀ g ∈ heightGone o ++ o.spent.flatten, Apart g o.dataBlock := by
    unfold RunOwn.ranges RunOwn.others at gaps
    obtain ⟨heights, rest⟩ := List.pairwise_cons.mp gaps
    obtain ⟨-, tail⟩ := List.pairwise_cons.mp rest
    obtain ⟨data, -⟩ := List.pairwise_cons.mp tail
    intro g mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨rfl, -⟩ := mem_heightGone mem
      exact heights _ (.tail _ (.head _))
    · exact (data g (List.mem_append_right _ mem)).symm
  have data : CleanData p H r o.data all (heightGone o) heap := by
    refine ⟨rows, by rw [length]; exact own, ?_, flat ▸ gaps.sublist sub, ?_, ?_⟩
    · rw [length]
      exact Heap.block_owned now.memory.dataLive.2
    · rw [flat, length]
      exact outside
    · rw [flat, length]
      exact List.forall_mem_cons.mpr ⟨away _ dataRange, fun g mem => away g (sub.subset mem)⟩
  have dataOff : Apart o.dataBlock (connectStack r) := away _ dataRange
  have dataOutside : ∀ g ∈ heightGone o, Apart g o.dataBlock := fun g mem =>
    outside g (List.mem_append_left _ mem)
  have mine := over.mine _ (.head _)
  have slot (z : Word × Nat) (part : Part z (connectStack r)) (above : Apart (cleanStack r) z) :
      Copy heap mid z.1 z.1 z.2 := freed.slot mine part above
  have vector : readLE mid (r 2 - 2200#64) 8 = o.data :=
    (read_copied (slot (r 2 - 2200#64, 8) (by region) (by region))).trans now.saved.vector
  have stop : readLE mid (r 2 - 2944#64) 8 = o.data + BitVec.ofNat 64 (296 * o.count) :=
    (read_copied (slot (r 2 - 2944#64, 8) (by region) (by region))).trans now.saved.stop
  have distinct : o.data + BitVec.ofNat 64 (296 * o.count) ≠ o.data := by
    intro same
    have := congrArg BitVec.toNat (add_left_cancel (same.trans (BitVec.add_zero _).symm))
    rw [toNat_small (a := 296 * o.count) (by omega)] at this
    change 296 * o.count = 0 at this
    omega
  have u2 := regs.u2
  have code' := connectFrees_loaded ((now.saved.code .connectBlock).frozen freed.same)
  rv_run code'
  refine leads_branch (fun yes => absurd yes distinct) fun _ => ?_
  rv_run code' 66
  refine name_regs fun w regs' => ?_
  have loop : CleanRegs r w o.data all.length 0 := by
    subst regs'
    refine ⟨by rv_fact, by rv_fact, by rv_fact, by rw [Nat.mul_zero, BitVec.add_zero]; rv_fact,
      by rw [length]; rv_fact, ?_⟩
    have := regs.kept
    clear u2
    rv_keeps
  clear regs' u2
  refine (cleanObjects tools.cover now.saved.host ((now.saved.code .connectBlock) |>
    connectFrees_loaded) stack data (by omega) loop (by simpa using freed)).mono ?_
  rintro out ⟨done, after, at_⟩
  rw [length] at done
  exact ⟨done, flat ▸ after, at_⟩

/-- The blocks of the vector of heights and of the spent outputs are apart from the data for the
script checks and from the undo data. -/
theorem clean_apart (now : EndOpen site lib cell x coins spent F' o len heap) :
    ∀ g ∈ heightGone o ++ o.spent.flatten ++ [o.dataBlock], ∀ y ∈ o.undoBlock :: undoOwn o.rows,
      Apart g y := by
  have gaps := now.memory.gaps
  unfold RunOwn.ranges RunOwn.others at gaps
  obtain ⟨heights, rest⟩ := List.pairwise_cons.mp gaps
  obtain ⟨undo, tail⟩ := List.pairwise_cons.mp rest
  obtain ⟨data, more⟩ := List.pairwise_cons.mp tail
  have cross := (List.pairwise_append.mp more).2.2
  intro g mem y other
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨rfl, -⟩ := mem_heightGone mem
      refine heights y ?_
      rcases List.mem_cons.mp other with rfl | other
      · exact .head _
      · exact .tail _ (.tail _ (List.mem_append_left _ other))
    · rcases List.mem_cons.mp other with rfl | other
      · exact (undo g (.tail _ (List.mem_append_right _ mem))).symm
      · exact (cross y other g mem).symm
  · obtain rfl := List.mem_singleton.mp mem
    rcases List.mem_cons.mp other with rfl | other
    · exact (undo _ (.head _)).symm
    · exact data y (List.mem_append_left _ other)

/-- The function deletes the data for the script checks. -/
theorem cleanStorage (tools : EarlyTools B lib m)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (regs : CleanRegs r u o.data o.count o.count)
    (freed : Freed H r heap (heightGone o ++ o.spent.flatten) mid) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4198#64, u, mid⟩ fun out =>
      CleanupRegs r out.regs ∧
        Freed H r heap (heightGone o ++ o.spent.flatten ++ [o.dataBlock]) out.mem ∧
          out.pc = coreRV64ConnectBlockBase + 4302#64 := by
  have stack := site.stack
  have over := now.memory.over
  have mine := over.mine _ (.head _)
  have some := now.memory.some
  have own := now.memory.dataOwn
  have nonzero := now.memory.dataLive.1
  have small : 296 * o.count < 2 ^ 64 := by
    have := own.read.1
    dsimp only at this
    omega
  have dataRange : o.dataBlock ∈ o.ranges := RunOwn.mem_ranges.mpr (.inr (.inr (.inl rfl)))
  have dataOff : Apart o.dataBlock (connectStack r) :=
    over.away _ (.head _) _ (List.mem_append_right _ dataRange)
  have outside : ∀ g ∈ heightGone o ++ o.spent.flatten, Apart g o.dataBlock := by
    have gaps := now.memory.gaps
    unfold RunOwn.ranges RunOwn.others at gaps
    obtain ⟨heights, rest⟩ := List.pairwise_cons.mp gaps
    obtain ⟨-, tail⟩ := List.pairwise_cons.mp rest
    obtain ⟨data, -⟩ := List.pairwise_cons.mp tail
    intro g mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨rfl, -⟩ := mem_heightGone mem
      exact heights _ (.tail _ (.head _))
    · exact (data g (List.mem_append_right _ mem)).symm
  have live : H.block mid o.data (296 * o.count) :=
    freed.since.still (by omega) nonzero now.memory.dataLive.2 outside freed.sizes
  have slot (z : Word × Nat) (part : Part z (connectStack r)) (above : Apart (cleanStack r) z) :
      Copy heap mid z.1 z.1 z.2 := freed.slot mine part above
  have edge : readLE mid (r 2 - 2184#64) 8 = o.data + BitVec.ofNat 64 (296 * o.count) :=
    (read_copied (slot (r 2 - 2184#64, 8) (by region) (by region))).trans now.saved.vectorEdge
  have u2 := regs.u2
  have u8 := regs.u8
  have code' := connectFrees_loaded ((now.saved.code .connectBlock).frozen freed.same)
  rv_run code'
  refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4230#64 := by subst regs'; rfl
  have w10 : w 10 = o.data := by subst regs'; rv_fact
  have w11 : w 11 = BitVec.ofNat 64 (296 * o.count) := by
    subst regs'
    change o.data + BitVec.ofNat 64 (296 * o.count) - o.data = _
    exact add_sub_cancel_word _ _
  replace regs : CleanupRegs r w := ⟨by subst regs'; rv_fact, by
    have := regs.kept
    subst regs'
    clear u2 u8
    rv_keeps⟩
  clear regs' u2 u8
  have below : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
  have call := leads_delete (r := w) (n := 296 * o.count) tools.cover (by rw [w1]; decide)
    (by rw [below]; region) w11 small (w10 ▸ live)
  refine leads_handed call now.saved.host.keep ?_
  rw [w1, w10, below]
  rintro q out top saved - release still
  have freed := freed.freed release still dataOff (by omega)
  replace regs := regs.after (w := q) (by rv_keeps)
  have queue : readLE out (r 2 - 3032#64) 8 = 0#64 :=
    (read_copied (freed.slot mine (z := (r 2 - 3032#64, 8)) (by region) (by region))).trans
      now.saved.queue
  clear call w1 w10 w11 below top saved release still
  have u2 := regs.u2
  have code' := connectFrees_loaded ((now.saved.code .connectBlock).frozen freed.same)
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have code' := connectWaits_loaded ((now.saved.code .connectBlock).frozen freed.same)
    rv_run code'
    refine .done ⟨?_, freed, rfl⟩
    dsimp only
    exact ⟨by have := regs.u2; rv_fact, by have := regs.kept; clear u2; rv_keeps⟩
  · rv_run code'
    refine .done ⟨?_, freed, rfl⟩
    dsimp only
    exact ⟨by have := regs.u2; rv_fact, by have := regs.kept; clear u2; rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The function destroys the undo data, checks the guard of its stack and returns. -/
theorem cleanReturn {v : Word} (tools : EarlyTools B lib m)
    (now : EndOpen site lib cell x coins spent F' o len heap) (regs : CleanupRegs r u)
    (value : readLE heap (r 2 - 3080#64) 8 = v)
    (freed : Freed H r heap (heightGone o ++ o.spent.flatten ++ [o.dataBlock]) mid) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4302#64, u, mid⟩ fun out =>
      out.pc = r 1 ∧ out.regs 2 = r 2 ∧ Keeps CoreSha.saved out.regs r ∧ out.regs 10 = v ∧
        ∃ gone, (∀ g ∈ gone, g ∈ o.ranges ∧ 0 < g.2) ∧
          Since H gone [cleanStack r] 0 heap out.mem ∧ Frozen p heap out.mem := by
  have stack := site.stack
  have over := now.memory.over
  have mine := over.mine _ (.head _)
  have vectors := now.undo
  have apart := clean_apart now
  have ranges (g : Word × Nat) (mem : g ∈ o.undoBlock :: undoOwn o.rows) : g ∈ o.ranges :=
    undo_ranges mem
  have away (g : Word × Nat) (mem : g ∈ o.ranges) : Apart g (connectStack r) :=
    over.away _ (.head _) g (List.mem_append_right _ mem)
  have slot (z : Word × Nat) (part : Part z (connectStack r)) (above : Apart (cleanStack r) z) :
      Copy heap mid z.1 z.1 z.2 := freed.slot mine part above
  have head : Copy heap mid (r 2 - 2224#64) (r 2 - 2224#64) 24 :=
    slot (r 2 - 2224#64, 24) (by region) (by region)
  have off : ∀ g ∈ heightGone o ++ o.spent.flatten ++ [o.dataBlock],
      ∀ y ∈ (o.undo, 24 * (o.count - 1)) :: undoOwn o.rows, Apart g y := apart
  have live : o.count - 1 = 0 ∧ o.undo = 0#64 ∨
      0 < o.count - 1 ∧ o.undo ≠ 0#64 ∧ H.block mid o.undo (24 * (o.count - 1)) := by
    rcases vectors.live with none | ⟨some, nonzero, live⟩
    · exact .inl none
    · exact .inr ⟨some, nonzero, freed.since.still (by omega) nonzero live
        (fun g mem => off g mem _ (.head _)) freed.sizes⟩
  have through : Through H H.room (heightGone o ++ o.spent.flatten ++ [o.dataBlock])
      [cleanStack r] 0 heap mid :=
    freed.since.through (fun g mem => ⟨g, mem, .refl⟩) freed.sizes freed.since.room
  have rowPart : Part (o.undo, 24 * o.rows.length) o.undoBlock :=
    .head (Nat.mul_le_mul_left _ now.memory.undoFit)
  have clear : ∀ g ∈ o.undoBlock :: undoOwn o.rows,
      ∀ q ∈ (heightGone o ++ o.spent.flatten ++ [o.dataBlock]) ++ [cleanStack r],
        Apart q g := fun g mem q hit => by
    rcases List.mem_append.mp hit with hit | hit
    · exact off q hit g mem
    · obtain rfl := List.mem_singleton.mp hit
      exact (away g (ranges g mem)).symm.mono (show Part (cleanStack r) (connectStack r) by region)
  have undoUsed : H.Owned heap o.undo (24 * o.rows.length) :=
    taken_part (now.memory.mine _ (ranges _ (.head _))) rowPart
  have entries : UndoRows p H o.undo o.rows mid := vectors.entries.through through undoUsed
    (fun q hit => (clear _ (.head _) q hit).mono_right rowPart)
    fun g mem q hit => clear g (.tail _ mem) q hit
  have first := vectors.first
  have last := vectors.last
  have edge := vectors.edge
  have u2 := regs.u2
  have code' := connectFrees_loaded ((now.saved.code .connectBlock).frozen freed.same)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 4330#64 := by subst regs'; rfl
  have w10 : w 10 = r 2 - 2224#64 := by
    have : w 10 = 720#64 + (r 2 + 18446744073709548672#64) := by
      subst regs'
      rfl
    rw [this]
    bv_decide
  replace regs : CleanupRegs r w := regs.after (by
    subst regs'
    clear u2
    rv_keeps)
  clear regs' u2
  have below : disposeStack w = cleanStack r := by
    unfold disposeStack cleanStack
    rw [regs.u2, BitVec.sub_sub]
    rfl
  have mid2 : readLE mid (w 10) 8 = o.undo ∧
      readLE mid (w 10 + 8#64) 8 = o.undo + BitVec.ofNat 64 (24 * o.rows.length) ∧
        readLE mid (w 10 + 16#64) 8 = o.undo + BitVec.ofNat 64 (24 * (o.count - 1)) := by
    rw [w10]
    exact ⟨by rv_fact, by rv_fact, by rv_fact⟩
  have site' : DisposeSite p lib H cell w o.undo (o.count - 1) o.rows mid := by
    refine ⟨⟨w10 ▸ vectors.object, ?_, mid2.1, mid2.2.1, mid2.2.2, vectors.fit, vectors.own, live,
      entries, vectors.gaps, w10 ▸ vectors.outer⟩, now.saved.host.frozen freed.same,
      (now.saved.links.frozen freed.same), tools.cover, by rw [w1]; decide, ?_, ?_, ?_, ?_⟩
    · rw [w10]
      exact freed.since.mine vectors.mine fun g mem =>
        (away g (by
          rcases List.mem_append.mp mem with mem | mem
          · rcases List.mem_append.mp mem with mem | mem
            · exact RunOwn.mem_ranges.mpr (.inl (mem_heightGone mem).1)
            · exact RunOwn.mem_ranges.mpr (.inr (.inr (.inr (.inr mem))))
          · exact RunOwn.mem_ranges.mpr (.inr (.inr (.inl
              (List.mem_singleton.mp mem)))))).mono_right
                (show Part (r 2 - 2224#64, 24) (connectStack r) by region)
    · rw [below]
      region
    · rw [regs.u2, BitVec.sub_sub]
      refine freed.since.mine (taken_part mine (show Part (r 2 - 7296#64, 4176) (connectStack r) by
        region)) fun g mem => (freed.away g mem).mono_right (by region)
    · rw [below, w10]
      region
    · intro g mem
      rw [below]
      exact (away g (ranges g mem)).mono_right (show Part (cleanStack r) (connectStack r) by
        region)
  have call := leads_undoDispose site'
  refine leads_handed call now.saved.host.keep ?_
  rw [w1]
  rintro q out top saved - ⟨gone, back, step⟩ still
  rw [below] at step
  have all := freed.since.follow step
  have sizes : ∀ g ∈ heightGone o ++ o.spent.flatten ++ [o.dataBlock] ++ gone,
      g ∈ o.ranges ∧ 0 < g.2 := by
    intro g mem
    rcases List.mem_append.mp mem with mem | mem
    · refine ⟨?_, freed.sizes g mem⟩
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact RunOwn.mem_ranges.mpr (.inl (mem_heightGone mem).1)
        · exact RunOwn.mem_ranges.mpr (.inr (.inr (.inr (.inr mem))))
      · exact RunOwn.mem_ranges.mpr (.inr (.inr (.inl (List.mem_singleton.mp mem))))
    · exact ⟨ranges g (back g mem).1, (back g mem).2⟩
  have done : Since H (heightGone o ++ o.spent.flatten ++ [o.dataBlock] ++ gone) [cleanStack r] 0
      heap out := all
  have frame (z : Word × Nat) (part : Part z (connectStack r)) (above : Apart (cleanStack r) z) :
      Copy heap out z.1 z.1 z.2 :=
    done.kept (taken_part mine part) (fun g mem => (away g (sizes g mem).1).mono_right part)
      (by simpa using above)
  have frozen : Frozen p heap out := freed.same.trans still
  obtain ⟨slotShown, slotFixed, slotValue, guard, guardFixed, keep, _⟩ :=
    now.saved.host.frozen frozen
  have kept : Keeps [3, 4] q r := fun k mem => by
    have one : q k = w k := saved k (by revert k; decide)
    exact one.trans (regs.kept k mem)
  have q2 : q 2 = r 2 - 3120#64 := top.trans regs.u2
  have entry := now.saved.toConnectEntry
  have sg : readLE out (r 2 - 120#64) 8 = readLE out cell 8 := by
    have copied := frame (r 2 - 120#64, 8) (by region) (by region)
    rw [read_copied copied, entry.sg]
    exact ((fixed_copy frozen guardFixed) |> read_copied).symm
  have s1 : readLE out (r 2 - 8#64) 8 = r 1 :=
    (read_copied (frame (r 2 - 8#64, 8) (by region) (by region))).trans entry.s1
  have s8 : readLE out (r 2 - 16#64) 8 = r 8 :=
    (read_copied (frame (r 2 - 16#64, 8) (by region) (by region))).trans entry.s8
  have s9 : readLE out (r 2 - 24#64) 8 = r 9 :=
    (read_copied (frame (r 2 - 24#64, 8) (by region) (by region))).trans entry.s9
  have s18 : readLE out (r 2 - 32#64) 8 = r 18 :=
    (read_copied (frame (r 2 - 32#64, 8) (by region) (by region))).trans entry.s18
  have s19 : readLE out (r 2 - 40#64) 8 = r 19 :=
    (read_copied (frame (r 2 - 40#64, 8) (by region) (by region))).trans entry.s19
  have s20 : readLE out (r 2 - 48#64) 8 = r 20 :=
    (read_copied (frame (r 2 - 48#64, 8) (by region) (by region))).trans entry.s20
  have s21 : readLE out (r 2 - 56#64) 8 = r 21 :=
    (read_copied (frame (r 2 - 56#64, 8) (by region) (by region))).trans entry.s21
  have s22 : readLE out (r 2 - 64#64) 8 = r 22 :=
    (read_copied (frame (r 2 - 64#64, 8) (by region) (by region))).trans entry.s22
  have s23 : readLE out (r 2 - 72#64) 8 = r 23 :=
    (read_copied (frame (r 2 - 72#64, 8) (by region) (by region))).trans entry.s23
  have s24 : readLE out (r 2 - 80#64) 8 = r 24 :=
    (read_copied (frame (r 2 - 80#64, 8) (by region) (by region))).trans entry.s24
  have s25 : readLE out (r 2 - 88#64) 8 = r 25 :=
    (read_copied (frame (r 2 - 88#64, 8) (by region) (by region))).trans entry.s25
  have s26 : readLE out (r 2 - 96#64) 8 = r 26 :=
    (read_copied (frame (r 2 - 96#64, 8) (by region) (by region))).trans entry.s26
  have s27 : readLE out (r 2 - 104#64) 8 = r 27 :=
    (read_copied (frame (r 2 - 104#64, 8) (by region) (by region))).trans entry.s27
  replace value : readLE out (r 2 - 3080#64) 8 = v :=
    (read_copied (frame (r 2 - 3080#64, 8) (by region) (by region))).trans value
  have link := site.link
  have code' := connectFrees_loaded ((now.saved.code .connectBlock).frozen frozen)
  have code2 := connectReturns_loaded ((now.saved.code .connectBlock).frozen frozen)
  clear call w1 w10 below mid2 site' top saved step
  have addr : 2824#64 + (r 2 + 18446744073709548672#64) = r 2 - 120#64 := by bv_decide
  rv_run code'
  rv_run code2
  all_goals try (rw [addr]; region)
  rw [addr, sg, BitVec.xor_self]
  refine leads_branch (fun _ => ?_) fun no => absurd rfl no
  rv_run code2
  rw [even_target _ link]
  refine .done ⟨?_, ?_, ?_, ?_, _, sizes, done, frozen⟩
  · rfl
  · dsimp only
    rv_fact
  · dsimp only
    clear q2
    rv_keeps
  · dsimp only
    rv_fact

/-- From here the function returns its memory and its value. -/
theorem endCleanup {v : Word} (tools : EarlyTools B lib m) (regs : CleanupRegs r u)
    (now : EndOpen site lib cell x coins spent F' o len heap)
    (value : readLE heap (r 2 - 3080#64) 8 = v) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4054#64, u, heap⟩ fun out =>
      out.pc = r 1 ∧ out.regs 2 = r 2 ∧ Keeps CoreSha.saved out.regs r ∧ out.regs 10 = v ∧
        HandingOver V (connectStack r :: (K.ranges ++ connectOutside r n)) (r 14) coins F m spent
          F' [] out.mem ∧ Frozen p heap out.mem ∧ Copy heap out.mem (r 12) (r 12) 72 ∧
            Copy heap out.mem (r 13 + 84#64) (r 13 + 84#64) 8 ∧ K.holds out.mem ∧
              (∀ h ∈ x, B.best (r 14) h F' out.mem) ∧
                ∃ gone, (∀ g ∈ gone, g ∈ o.ranges ∧ 0 < g.2) ∧
                  Since H gone [cleanStack r] 0 heap out.mem := by
  have stack := site.stack
  refine (cleanHeights tools regs now).bind ?_
  rintro ⟨pc, q, mid⟩ ⟨regs1, freed, rfl⟩
  dsimp only at regs1 freed ⊢
  refine (cleanData tools regs1 now freed).bind ?_
  rintro ⟨pc, q2, mid2⟩ ⟨loop, freed2, atData⟩
  dsimp only at loop freed2 atData ⊢
  subst atData
  refine (cleanStorage tools now loop freed2).bind ?_
  rintro ⟨pc, q3, mid3⟩ ⟨regs3, freed3, atStorage⟩
  dsimp only at regs3 freed3 atStorage ⊢
  subst atStorage
  refine (cleanReturn tools now regs3 value freed3).mono ?_
  rintro out ⟨back, top, kept, result, gone, sizes, since, same⟩
  have over := now.memory.over
  have parts : ∀ z ∈ [cleanStack r], ∃ s ∈ connectStack r :: (K.ranges ++ connectOutside r n),
      Part z s := List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩
  have released := over.release since same (fun g mem => (sizes g mem).1)
    (fun g mem => (sizes g mem).2) parts
  rw [Nat.add_zero] at released
  have clear : ∀ z ∈ gone ++ [cleanStack r], ∀ f ∈ F', Apart z f := fun z mem f inside => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (over.gap z (sizes z mem).1 f inside).symm
    · obtain ⟨s, from_, part⟩ := parts z mem
      exact ((over.away s from_ f (List.mem_append_left _ inside)).mono_right part).symm
  have kept' (z : Word × Nat) (inside : z ∈ connectStack r :: (K.ranges ++ connectOutside r n))
      (gap : Apart (cleanStack r) z) : Copy heap out.mem z.1 z.1 z.2 :=
    since.kept (over.mine z inside)
      (fun g mem => over.away z inside g (List.mem_append_right _ (sizes g mem).1))
      (by simpa using gap)
  have apartStack (z : Word × Nat) (inside : z ∈ K.ranges ++ connectOutside r n) :
      Apart (cleanStack r) z := by
    have off : Apart z (connectStack r) := by
      rcases List.mem_append.mp inside with inside | inside
      · exact site.cached z inside
      · exact (site.gaps z inside).1
    exact off.symm.mono (show Part (cleanStack r) (connectStack r) by region)
  have marked : (r 13 + 84#64, 8) ∈ connectOutside r n := by simp
  refine ⟨back, top, kept, result, released, same,
    kept' _ (.tail _ (List.mem_append_right _ verdict_outside))
      (apartStack _ (List.mem_append_right _ verdict_outside)),
    kept' _ (.tail _ (List.mem_append_right _ marked))
      (apartStack _ (List.mem_append_right _ marked)),
    K.after now.caches same fun z inside => kept' z (.tail _ (List.mem_append_left _ inside))
      (apartStack z (List.mem_append_left _ inside)),
    fun h mem => B.after (now.best h mem) over.view since same (fun g mem => (sizes g mem).2) clear,
    gone, sizes, since⟩

end BtcLean.Impl.ISA.RV64.Chain
