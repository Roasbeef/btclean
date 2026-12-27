import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Renamed
import BtcLean.Impl.ISA.RV64.Chain.IndexEntry
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.EntryLinked
import BtcLean.Impl.ISA.X86.Chain.IndexAdd.Wrote
import BtcLean.Impl.ISA.X86.Chain.IndexBest
import BtcLean.Impl.ISA.X86.Chain.IndexSet

/-!
  # The new index entry of Core on x86-64 is complete

  Checked claims:
  * `new_entry`: the parts of `AddToBlockIndex` give a new entry on top of its branch.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain hiding Host IndexFrame IndexSite IndexCover insertParts wroteParts
  entryParts lateParts EntryRun EntryLinked bestParts joinParts new_entry
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M b best fs z c : Word}
  {n n' : Nat} {ks ks' : List Word} {name : Word → Hash256} {t : Shape} {key : Word → Word}
  {x : BlockHeader} {rest : Branch} {r : Nat → Word} {m heap mid out : Memory}
  {gone : List (Word × Nat)}

/-- A readable node does not wrap around the address space. -/
private theorem above_null (read : Span (reads p) z 200) : (z + 8#64).toNat + 32 < 2 ^ 64 := by
  have := read.1
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The entry after the last two parts. -/
theorem new_entry (site : IndexSite p lib H M b n ks name t key x rest best fs r m)
    (run : EntryLinked p lib H M b n ks name t x rest fs r m z c n' ks' gone (insertCost ks) heap)
    (work : number heap (z + 80#64) 32 = coreChainWork (x :: rest.headers))
    (first : Changes (bestParts z r) heap mid) (status : readLE mid (z + 128#64) 4 = 2#64)
    (slot : readLE mid (r 2) 8 = nextBest m best (z + 40#64) (coreChainWork (x :: rest.headers)))
    (set : Joined (user p) H (M + 128#64) t key (z + 40#64) mid out)
    (last : Since H [] (joinParts M t r) 1 mid out) (same : Frozen (user p) mid out) :
    NewEntry (user p) H M b n ks name t key x rest best (r 2) m z c n' ks' gone
        (wroteParts M b n ks t r) (units (8 * (4 * ks.length + 32)) + 2) out ∧
      IndexFrame p fs r m out := by
  have own := run.own
  have stack := site.stack
  have slotOwn := site.slot
  have node := H.inside heap z 200 run.live
  have low : Part (r 4 - 4568#64, 4504) (r 4 - 4568#64, 4576) := by region
  have late := run.late site
  have step : Since H [] (bestParts z r) 0 heap mid := .changes first (by
    simp only [bestParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨used_part node (by region), late (r 2, 8) (by simp [lateParts]),
      used_part (late (r 4 - 4568#64, 4504) (by simp [lateParts])) (by dsimp only; region)⟩)
  have whole : Since H [] (lateParts M z t r) 1 heap out := by
    refine ((step.parts ?_).trans last (by simp) fun q mem => .inl ⟨q, ?_, .refl⟩).less (by decide)
    · simp only [bestParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      exact ⟨⟨(z + 40#64, 152), by simp [lateParts], by region⟩,
        ⟨(r 2, 8), by simp [lateParts], .refl⟩, ⟨_, .head _, by region⟩⟩
    · simp only [joinParts, lateParts, List.mem_cons] at mem ⊢
      tauto
  have same' : Frozen (user p) heap out := (changes_frozen (p := user p) first (by
    simpa using ⟨by region, by region, by region⟩)).trans same
  obtain ⟨frame, live, table⟩ := run.stays site whole same' fun s mem => ⟨s, mem, .refl⟩
  have nodeMid : H.Owned mid z 200 := step.owned node
  have joins (a : Word) (k : Nat) (stackGap : Apart (r 4 - 4568#64, 4576) (a, k))
      (setGap : ∀ q ∈ setParts (M + 128#64) t.list, Apart q (a, k)) (own : H.Owned mid a k) :
      Copy mid out a a k := last.copy own (List.forall_mem_cons.mpr ⟨stackGap.mono low, setGap⟩)
  have nodeKept : Copy mid out z z 200 := joins z 200 (run.fresh.apart site.stackTaken).symm
    (fun q mem => (run.fresh.apart (site.set.used q mem)).symm) nodeMid
  have slotKept : Copy mid out (r 2) (r 2) 8 := joins (r 2) 8 (site.gap _ (.head _))
    (fun q mem => (site.slotGap q (by simp [indexParts, mem])).symm)
      (step.owned (late (r 2, 8) (by simp [lateParts])))
  have nodeStack : Apart (r 4 - 4568#64, 4576) (z, 200) := (run.fresh.apart site.stackTaken).symm
  have slotNode : Apart (r 2, 8) (z, 200) := (run.fresh.apart site.slotTaken).symm
  have keep (o k : Nat) (fit : o + k ≤ 200) (away : o + k ≤ 128 ∨ 132 ≤ o) :
      Copy heap out (z + BitVec.ofNat 64 o) (z + BitVec.ofNat 64 o) k := by
    have part : Part (z + BitVec.ofNat 64 o, k) (z, 200) := part_slice fit
    refine copy_trans (copy_slice nodeKept fit) (changes_copy first ?_)
    simp only [bestParts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, slotNode.mono_right part, (nodeStack.mono (by region)).mono_right part⟩
    rcases away with below | above
    · exact slice_apart (o := o) (q := 128) (j := 4) below (by decide)
    · exact (slice_apart (o := 128) (k := 4) above (by omega)).symm
  have links : Copy heap out (z + 40#64) (z + 40#64) 28 := keep 40 28 (by decide) (by decide)
  have works : Copy heap out (z + 80#64) (z + 80#64) 32 := keep 80 32 (by decide) (by decide)
  have fields := run.fields.copied (keep 112 16 (by decide) (by decide))
    (keep 132 48 (by decide) (by decide))
  have named := run.named
  have previous := run.previous
  have skip := run.skip
  have height := run.height
  have inner (o k : Nat) (fit : 8 ≤ o ∧ o + k ≤ 200) :
      Part (z + BitVec.ofNat 64 o, k) (z + 8#64, 192) := by
    have := part_slice (a := z + 8#64) (n := 192) (o := o - 8) (k := k) (by omega)
    rwa [BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 (o - 8) = BitVec.ofNat 64 o by
      rw [← BitVec.ofNat_add]; congr 1; omega] at this
  have parts : ∀ s ∈ entrySeal z, Part s (z + 8#64, 192) := by
    simp only [entrySeal, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨inner 8 32 (by decide), inner 192 8 (by decide), inner 40 28 (by decide),
      inner 80 32 (by decide), inner 132 48 (by decide)⟩
  have behind : Part (z + 8#64, 192) (z, 200) := by region
  have table := table.resealed (T := entrySeal z) (by simp [nodeSeal, entrySeal])
    (fun s mem => (run.fresh.apart site.table.taken).mono ((parts s mem).trans behind))
    fun s mem q link => (run.nodeClear q link).mono (parts s mem)
  refine ⟨⟨run.same.trans same', own, live, run.fresh, run.perm, run.old, run.array, ?_, table,
    ?_, fields.count, fields.total, by x_fact, by x_fact, ⟨_, set,
    fun q mem => step.owned (run.table.used q mem), fun a k own gap => step.owned fun i lt =>
      run.since.used _ (own i lt) (outside_iff.mpr fun q mem hit =>
        gap q mem _ hit (hits_offset lt))⟩⟩, frame⟩
  · refine ((run.since.parts fun q mem => ⟨q, ?_, .refl⟩).after whole fun q mem => ?_).less (by
      rw [insertCost]
      omega)
    · simp only [insertParts, wroteParts, List.mem_cons, List.mem_append] at mem ⊢
      exact mem.imp_right fun mem => .inr (.inl mem)
    · rcases site.late mem with rfl | ⟨_, _, inside⟩
      · exact .inr fun a hit => run.fresh a ((show Part (z + 40#64, 152) (z, 200) by region) a hit)
      · exact .inl inside
  have node := table.nodes z (run.perm.mem_iff.mpr (.head _))
  rw [Function.update_self] at node
  have move (k : Nat) : z + 40#64 + BitVec.ofNat 64 k = z + BitVec.ofNat 64 (40 + k) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have size : x.hash.bytes.length = 32 := x.hash.length_val
  constructor
  case links =>
    exact given_sealed (show Shown (reads p) 8 (z + 40#64, 28) by region)
      (by simp [entrySeal]) .refl
  case total =>
    rw [show z + 40#64 + 40#64 = z + 80#64 from move 40]
    exact given_sealed (show Shown (reads p) 4 (z + 80#64, 32) by region)
      (by simp [entrySeal]) .refl
  case fields =>
    rw [show z + 40#64 + 92#64 = z + 132#64 from move 92]
    exact given_sealed (show Shown (reads p) 4 (z + 132#64, 48) by region)
      (by simp [entrySeal]) .refl
  case small => exact site.small
  case hash =>
    refine ⟨z + 8#64, by x_fact, ⟨?_, ?_, node.name⟩⟩
    · rw [size]
      exact given_sealed (show Shown (reads p) 1 (z + 8#64, 32) by region)
        (by simp [entrySeal]) .refl
    · rw [size]
      exact above_null own.read
  case previous =>
    rw [show z + 40#64 + 8#64 = z + 48#64 from move 8]
    x_fact
  case skip =>
    rw [show z + 40#64 + 16#64 = z + 56#64 from move 16]
    rwa [show readLE out (z + 56#64) 8 = readLE heap (z + 56#64) 8 by x_fact]
  case height =>
    rw [show z + 40#64 + 24#64 = z + 64#64 from move 24]
    x_fact
  case work =>
    rw [show z + 40#64 + 40#64 = z + 80#64 from move 40, ← work]
    refine number_same ?_ ?_ ?_ ?_ <;> x_fact
  case version =>
    rw [show z + 40#64 + 92#64 = z + 132#64 from move 92]
    exact fields.version
  case root =>
    rw [show z + 40#64 + 96#64 = z + 136#64 from move 96]
    exact fields.root
  case time =>
    rw [show z + 40#64 + 128#64 = z + 168#64 from move 128]
    exact fields.time
  case bits =>
    rw [show z + 40#64 + 132#64 = z + 172#64 from move 132]
    exact fields.bits
  case nonce =>
    rw [show z + 40#64 + 136#64 = z + 176#64 from move 136]
    exact fields.nonce

end BtcLean.Impl.ISA.X86.Chain
