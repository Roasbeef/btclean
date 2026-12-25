import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.RV64.ModelMemory
import BtcLean.Impl.ISA.Spend.BodyShort

/-!
  # The transaction and the witness of the example memory on RV64

  Checked claims:
  * The memory decodes to the transaction, and all its parts are inputs.
  * The record of the input refers to the witness.
  * The rows of the witness hold its items.
  * The three cached hashes belong to the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Loose Row Witnessed)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.Spend.TxFixture (BodyAt Held Loader Misses Slice scriptPtr)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized count entry)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : Scene} {a x : Word} {k n : Nat}

/-- The parts of the fixture are inputs. -/
theorem held_given (h : Held x.toNat) : given x := by
  unfold Held at h
  refine .inl ⟨by omega, fun mine => ?_⟩
  have := records mine
  omega

/-- The memory decodes to the transaction. -/
theorem transaction (l : c.Fits) : Spans given c.start 0x2000 ∧ Aligned c.start 0x2000 ∧
    Sized c.start 0x2000 ∧ Spend.TxRead.body c.start 0x2000 = c.body ∧
      (count c.start (0x2000 + 8) = c.body.inputs.val.length ∧
        entry c.start (0x2000 + 8) c.index = 0x4000) := by
  classical
  let m : Memory := fun x => if Slice x.toNat then c.plain x else c.start x
  have load : Loader m c.body c.index c.input c.sig c.pk segments := { loader l with
    kept := fun x h => by
      refine Eq.trans ?_ ((loader l).kept x h)
      change (if _ then _ else _) = _
      split
      · rfl
      rename_i away
      unfold Spend.TxFixture.Region at h
      exact start_plain l (by omega) away }
  have seen : BodyAt m 0x2000 c.index c.body := load.complete
  have small : (c.body.inputs.val[c.index]'seen.valid).scriptSig.code.val.length ≤ 10000 := by
    rw [(List.getElem?_eq_some_iff.mp l.selected).choose_spec]
    exact l.sig
  obtain ⟨spans, lined, full, body, rest⟩ := seen.sliced (P := given) (heap := c.start) small
    (fun x away => (ite_eq_right away).symm) (by unfold Misses; decide) (by decide)
    (interval (by decide) fun x lo hi => .inl ⟨by
      rw [show (0x2000 : Word).toNat = 0x2000 from rfl] at lo hi; omega, fun mine => by
        have := records mine
        rw [show (0x2000 : Word).toNat = 0x2000 from rfl] at hi
        omega⟩) fun x h => held_given h
  exact ⟨spans, lined, ⟨full, by rw [body]; exact l.bounds.short⟩, body, rest⟩

/-- The item `k` of the witness in memory. -/
def Scene.item (c : Scene) (k : Nat) : Item :=
  ⟨scriptPtr Scene.store c.items k, (c.items.getD k []).length, c.items.getD k []⟩

/-- The first `n` items, with the last one first. -/
def Scene.things (c : Scene) : Nat → List Item
  | 0 => []
  | n + 1 => c.item n :: c.things n

/-- The list has `n` items. -/
theorem things_length : (c.things n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Scene.things, List.length_cons, ih]

/-- All items are the witness. -/
theorem things_bytes : ((c.things c.items.length).map Item.bytes).reverse = c.items := by
  have all : ∀ n ≤ c.items.length, ((c.things n).map Item.bytes).reverse = c.items.take n := by
    intro n le
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Scene.things, List.map_cons, List.reverse_cons, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega)]
      simp [Scene.item, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n <
        c.items.length by omega)]
  exact (all _ le_rfl).trans List.take_length

/-- The addresses above the stack are inputs. -/
theorem high_given (high : 0x800000000000 ≤ a.toNat) (fits : a.toNat + n ≤ 2 ^ 64) :
    Span (Seen permissions given) a n :=
  interval fits fun _ lo _ => ⟨given_readable (.inr (high.trans lo)), .inr (high.trans lo)⟩

/-- The bytes of an item. -/
private theorem item_at (l : c.Fits) (lt : k < c.items.length) :
    Loose (c.item k) permissions given c.start := by
  have few := l.size
  have get : c.items.getD k [] = c.items[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
  have part : (c.items.take k).flatten.length + c.items[k].length ≤ c.items.flatten.length := by
    conv => rhs; rw [← List.take_append_drop k c.items]
    rw [List.flatten_append, List.drop_eq_getElem_cons lt, List.flatten_cons]
    simp only [List.length_append]
    omega
  have place : (scriptPtr Scene.store c.items k).toNat =
      0x800000020000 + (c.items.take k).flatten.length := by
    rw [scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      show Scene.store.toNat = 0x800000020000 from rfl]
    omega
  unfold Scene.item
  rw [get]
  refine ⟨high_given (by dsimp only; omega) (by dsimp only; omega), fun j hj => ?_, le_rfl,
    by dsimp only; omega⟩
  exact Spend.TxFixture.poolAt (witness_at l (by simp [Scene.witness])) k lt j hj

/-- A row of the table of items. -/
private theorem row_at (l : c.Fits) (lt : k < c.items.length) :
    Row c.start (StackPush.slot Scene.table k) (c.item k) := by
  have cell (o : Nat) (few : o < 3) : readLE c.start (Scene.table + word (8 * (3 * k + o))) 8 =
      Scene.header (scriptPtr Scene.store c.items k) (c.items.getD k []).length o := by
    refine (Spend.TxFixture.slotAt (3 * k + o) (by omega) fun j hj _ =>
      witness_at l (.tail _ (.head _)) j hj).trans ?_
    rw [show (3 * k + o) / 3 = k by omega, show (3 * k + o) % 3 = o by omega]
  have at_ (o : Nat) : StackPush.slot Scene.table k + BitVec.ofNat 64 (8 * o) =
      Scene.table + word (8 * (3 * k + o)) := by
    rw [StackPush.slot, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    congr 2
    omega
  exact ⟨(congrArg (readLE _ · 8) (at_ 0)).trans (cell 0 (by decide)),
    (congrArg (readLE _ · 8) (at_ 1)).trans (cell 1 (by decide)),
    (congrArg (readLE _ · 8) (at_ 2)).trans (cell 2 (by decide))⟩

/-- The memory holds the witness. -/
theorem witnessed (l : c.Fits) :
    Witnessed permissions given c.start Scene.table (c.things c.items.length) where
  rows := by
    have all : ∀ n ≤ c.items.length, BtcLean.Impl.ISA.Loop.Rows c.start Scene.table
        (c.things n) := by
      intro n le
      induction n with
      | zero => trivial
      | succ n ih =>
        refine ⟨?_, ih (by omega)⟩
        rw [things_length]
        exact row_at l (by omega)
    exact all _ le_rfl
  table := by
    have := l.items
    rw [things_length]
    exact high_given (by decide) (by
      rw [show Scene.table.toNat = 0x800000000000 from rfl]
      omega)
  lined := by decide
  bytes := by
    have all : ∀ n ≤ c.items.length, ∀ x ∈ c.things n, Loose x permissions given c.start := by
      intro n le
      induction n with
      | zero => exact fun x mem => absurd mem List.not_mem_nil
      | succ n ih =>
        intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact item_at l (by omega)
        exact ih (by omega) x mem
    exact all _ le_rfl

/-- The record of the input refers to the table of items. -/
theorem slice_at (l : c.Fits) : NewEngine.SliceAt c.start 0x4040 Scene.table
    (word c.items.length) (word c.items.length) := by
  have cell (o : Nat) (few : o < 3) : readLE c.start (0x4040 + word (8 * o)) 8 =
      Scene.header Scene.table c.items.length o :=
    Spend.TxFixture.slotAt o few fun j hj _ => witness_at l (.head _) j hj
  exact ⟨cell 0 (by decide), cell 1 (by decide), cell 2 (by decide)⟩

/-- A part of the cached hashes. -/
private theorem sum_at (l : c.Fits) (off : Nat) (fits : off + 32 ≤ 96) :
    ShaReply.argument c.start (Scene.cache + word off) 32 = (c.sums.drop off).take 32 := by
  have total : c.sums.length = 96 := by simp [Scene.sums, Sha256.sha256d_length]
  have size : ((c.sums.drop off).take 32).length = 32 := by
    rw [List.length_take, List.length_drop]
    omega
  refine ShaReply.reads (by rw [size]; rfl) (by omega) fun j hj => ?_
  rw [size] at hj
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  refine (witness_at l (seg := .image Scene.cache (c.sums.map UInt8.toBitVec).toArray)
    (by simp [Scene.witness]) (off + j) (by
      change off + j < (c.sums.map UInt8.toBitVec).toArray.size
      rw [List.size_toArray, List.length_map]
      omega)).trans ?_
  change (c.sums.map UInt8.toBitVec).toArray[off + j]! = _
  rw [getElem!_pos _ _ (by rw [List.size_toArray, List.length_map]; omega)]
  simp

/-- The cached hashes belong to the transaction. -/
theorem cached_hashes (l : c.Fits) :
    CachedHashes (Seen permissions given) c.start Scene.cache c.body := by
  have len := Sha256.sha256d_length
  refine ⟨high_given (by decide) (by decide), ?_, ?_, ?_⟩
  · refine (show _ = _ from by simpa [word] using sum_at l 0 (by decide)).trans ?_
    simp [Scene.sums, len]
  · refine (show _ = _ from sum_at l 32 (by decide)).trans ?_
    simp [Scene.sums, len]
  · refine (show _ = _ from sum_at l 64 (by decide)).trans ?_
    rw [Scene.sums, ← List.append_assoc, List.drop_left' (by simp [len]),
      List.take_of_length_le (len _).le]

end BtcLean.Impl.ISA.RV64.Model
