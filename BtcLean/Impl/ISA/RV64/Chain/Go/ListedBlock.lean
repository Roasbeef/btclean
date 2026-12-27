import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.RV64.Chain.Go.NewTxList
import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # A block after the first call of Block.Transactions

  From here on no function changes the new slice, its array and the new structures, except
  for the caches in the structures.

  Checked claims:
  * `NewTxList.lasting`: a caller can use all of this as inputs.
  * `NewTxList.rows`: the array points to the structures.
  * `NewTxList.block`: then the block has a complete list of transactions.
  * `listRanges_away`: a range that meets no new object meets none of these inputs.
  * `NewTxList.cells`: the caches do not meet these inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules

/-- The ranges of the slice in the structure at `a`, of its array at `d` and of the
structures at `bs` without their caches. -/
def listedRanges (a d : Word) (n : Nat) (bs : List Word) : List (Word × Nat) :=
  (a + 72#64, 25) :: (d, 8 * n) :: bs.flatMap fun b => [(b, 8), (b + 32#64, 32)]

variable {α : Type} {G : Program} {S : Given} {m heap : Memory} {a d : Word} {bs : List Word}
  {b : BtcLean.Block} {txs : List Tx} {stride : Nat} {P : Word → α → Prop}

/-- An array is one if each element is right. -/
theorem Rows.of_at {xs : List α} (h : ∀ i (lt : i < xs.length),
    Shown G.p.readable 8 (a + BitVec.ofNat 64 (stride * i), stride) ∧
      Within S.I (a + BitVec.ofNat 64 (stride * i), stride) ∧
        P (a + BitVec.ofNat 64 (stride * i)) xs[i]) : Rows G S stride P a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    have first := h 0 (Nat.succ_pos _)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at first
    refine ⟨first.1, first.2.1, first.2.2, ih fun i lt => ?_⟩
    have := h (i + 1) (Nat.succ_lt_succ lt)
    rwa [Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- All of these ranges are in use, and they are not on the stack. -/
theorem NewTxList.lasting (list : NewTxList G S m heap a d bs txs) (world : World G S m)
    (own : Lasting G heap (a + 72#64, 25)) :
    ∀ s ∈ listedRanges a d txs.length bs, Lasting G heap s := by
  refine List.forall_mem_cons.mpr ⟨own, List.forall_mem_cons.mpr
    ⟨list.fresh.lasting world (List.forall_mem_nil _), fun s mem => ?_⟩⟩
  obtain ⟨b, one, two⟩ := List.mem_flatMap.mp mem
  have box := (list.boxes.fresh (b, 64) (List.mem_map_of_mem one)).lasting world
    (List.forall_mem_nil _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at two
  rcases two with rfl | rfl
  · exact box.part (by region)
  · exact box.part (by region)

/-- One of the structures. -/
theorem NewBox.at_ {K : List (Word × Nat)} {c : Word} {tx : Tx} (box : NewBox G S heap c tx)
    (still : Still S.I S.start heap) (cells : Owned G.p.readable G.p.writable 8 (c, 64))
    (one : (c, 8) ∈ K) (two : (c + 32#64, 32) ∈ K) : BoxAt G (S.keep heap K) c tx := by
  have more : Extends S (S.keep heap K) := extends_keep still
  obtain ⟨msg, -, -, -, raw⟩ := box
  refine ⟨cells.toShown, by region, keep_within one, keep_within two, more.tx msg, ?_⟩
  refine raw.imp (fun h => h) fun ⟨cap, text, real, len, space, fit, small⟩ =>
    ⟨cap, more.text text, real, ?_, ?_, fit, small⟩
  · rw [BitVec.add_assoc]
    exact len
  · rw [BitVec.add_assoc]
    exact space

/-- The array points to the structures. -/
theorem NewTxList.rows (list : NewTxList G S m heap a d bs txs) (still : Still S.I S.start heap)
    (_ : txs.length < 2 ^ 63) :
    Pointers G (S.keep heap (listedRanges a d txs.length bs))
      (BoxAt G (S.keep heap (listedRanges a d txs.length bs))) d txs := by
  have length : bs.length = txs.length := list.boxes.boxes.length_eq
  refine Rows.of_at fun i lt => ?_
  have mem : bs[i] ∈ bs := List.getElem_mem (by omega)
  have slot := list.boxes.slots i (by omega)
  have inner {s : Word × Nat} (one : s ∈ [(bs[i], 8), (bs[i] + 32#64, 32)]) :
      s ∈ listedRanges a d txs.length bs :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, mem, one⟩))
  refine ⟨?_, ?_, ?_⟩
  · exact word_shown list.array.toShown lt
  · have array : Within (S.keep heap (listedRanges a d txs.length bs)).I (d, 8 * txs.length) :=
      keep_within (List.mem_cons_of_mem _ List.mem_cons_self)
    exact array.part (Part.at_ (s := (d, _)) _ _ (by
      have := Nat.mod_le (8 * i) (2 ^ 64)
      rw [BitVec.toNat_ofNat]
      dsimp only
      omega))
  · change BoxAt G _ (readLE heap (d + BitVec.ofNat 64 (8 * i)) 8) _
    rw [slot]
    exact (List.forall₂_iff_get.mp list.boxes.boxes).2 i (by omega) lt |>.at_ still
      (list.boxes.cells _ mem) (inner (.head _)) (inner (.tail _ (.head _)))

/-- The block has a complete list. -/
theorem NewTxList.block (list : NewTxList G S m heap a d bs b.txs.val)
    (still : Still S.I S.start heap) (shown : Shown G.p.readable 8 (a, 104))
    (own : Within S.I (a, 32)) (msg : BlockAt G S (S.data a) b) :
    BlockBoxAt G (S.keep heap (listedRanges a d b.txs.val.length bs)) a b := by
  have more : Extends S (S.keep heap (listedRanges a d b.txs.val.length bs)) := extends_keep still
  have small := msg.count.small
  have start : (S.keep heap (listedRanges a d b.txs.val.length bs)).data (a + 72#64) = d := list.ptr
  refine ⟨shown, more.within (own.part (by region)), keep_within List.mem_cons_self, ?_, ?_, ?_,
    list.flag⟩
  · rw [more.data (own.part (by region))]
    exact more.block msg
  · refine ⟨?_, small, _, ?_, le_rfl, small⟩
    · rw [BitVec.add_assoc]
      exact list.len
    · rw [BitVec.add_assoc]
      exact list.cap
  · rw [start]
    exact list.rows still small

/-- Ranges away from the slice, the array and the structures are away from the inputs. -/
theorem listRanges_away {n : Nat} {l : List (Word × Nat)} (slice : Away (a + 72#64, 25) l)
    (array : Away (d, 8 * n) l) (boxes : ∀ s ∈ boxRanges bs, Away s l) :
    ∀ s ∈ listedRanges a d n bs, Away s l := by
  refine List.forall_mem_cons.mpr ⟨slice, List.forall_mem_cons.mpr ⟨array, fun s mem => ?_⟩⟩
  obtain ⟨b, one, two⟩ := List.mem_flatMap.mp mem
  have box := boxes (b, 64) (List.mem_map_of_mem one)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at two
  rcases two with rfl | rfl
  · exact fun t at_ x hit => box t at_ x ((show Part (b, 8) (b, 64) by region) x hit)
  · exact fun t at_ x hit => box t at_ x ((show Part (b + 32#64, 32) (b, 64) by region) x hit)

/-- The caches are away from the inputs. -/
theorem NewTxList.cells (list : NewTxList G S m heap a d bs txs)
    (slice : ∀ s ∈ boxRanges bs, Apart s (a + 72#64, 25)) :
    ∀ s ∈ boxCells bs, Away s (listedRanges a d txs.length bs) := by
  intro s mem
  obtain ⟨c, one, rfl⟩ := List.mem_map.mp mem
  have inner : Part (c + 8#64, 24) (c, 64) := by region
  have self := List.mem_map_of_mem (f := fun b : Word => (b, 64)) one
  refine List.forall_mem_cons.mpr ⟨(slice _ self).mono inner, List.forall_mem_cons.mpr
    ⟨fun x hit => list.away _ self _ List.mem_cons_self x (inner x hit), fun t two => ?_⟩⟩
  obtain ⟨b, other, three⟩ := List.mem_flatMap.mp two
  simp only [List.mem_cons, List.not_mem_nil, or_false] at three
  by_cases same : c = b
  · subst same
    rcases three with rfl | rfl <;> region
  · have : Std.Symm fun a b : Word => Apart (a, 64) (b, 64) := ⟨fun _ _ h => h.symm⟩
    have far : Apart (c, 64) (b, 64) :=
      (List.pairwise_map.mp list.boxes.apart).forall one other same
    have part : Part t (b, 64) := by rcases three with rfl | rfl <;> region
    exact fun x hit meet => far x (inner x hit) (part x meet)

end BtcLean.Impl.ISA.RV64.Go
