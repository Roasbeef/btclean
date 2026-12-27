import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Go.ViewIn
import BtcLean.Impl.ISA.RV64.Chain.Model.Renew

/-!
  # A new last block for a view in the simple program

  Checked claims:
  * `tipNodes_slots`: the array has the nodes of the chain.
  * `renewed`: the view has the chain with the new last block, and no node is a changed one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go Wide

/-- The nodes of the chain with `n` blocks and the last node `a`, as an array. -/
def tipNodes (m : Memory) (a : Word) (n i : Nat) : BitVec 8 :=
  (back ⟨fun _ => True, m⟩ a (n - 1 - i / 8)).extractLsb' (8 * (i % 8)) 8

variable {serve : Word → State → State} {S : Given} {m : Memory} {a : Word} {l : List BlockHeader}

/-- The new array has the nodes. -/
theorem tipNodes_slots {x : Word} {out : Memory}
    (chain : ChainAt (program serve) S a l) (still : Still S.I S.start m)
    (new : ∀ i < 8 * l.length, out (x + BitVec.ofNat 64 i) = tipNodes m a l.length i) :
    Slots out x l.length fun k => back S a (l.length - 1 - k) := by
  intro k lt
  have e : Extends S ⟨fun _ => True, m⟩ := ⟨fun _ _ => trivial, still⟩
  dsimp only
  rw [← e.back chain (by omega)]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have := new (8 * k + i / 8) (by omega)
  rw [tipNodes, show (8 * k + i / 8) / 8 = k by omega, show (8 * k + i / 8) % 8 = i / 8 by omega]
    at this
  rw [readLE_bit _ _ (by decide), decide_eq_true (by omega), Bool.true_and, Tokenizer.word,
    BitVec.add_assoc, ← BitVec.ofNat_add, this, BitVec.getLsbD_extractLsb',
    decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.div_add_mod]

/-- The simple functions give the view a new last block. They leave the other objects alone. -/
theorem renewed {r : Nat → Word} {i v d p : Word} {ks hs cs : List (Word × Nat)} {n k depth : Nat}
    {cost : Nat} {K : Finset Word}
    (ready : Ready (program serve) S r m [(r 2 + 8#64, k), (i + 24#64, 24), (i + 56#64, 8), (v, 32)]
      (ks ++ (p, n) :: (hs ++ cs)) depth cost)
    (able : ∀ s ∈ (p, n) :: (hs ++ cs), Able (program serve) S s)
    (lock : LockAt m (i + 24#64) 0#64 0#64 0#64) (set : readLE m (i + 56#64) 8 = d)
    (marks : indexMaps.marks m d hs K) (free : readLE m v 4 = 0#64)
    (node : ChainAt (program serve) S a l) (room : 8 * l.length ≤ heap.room m) :
    Grows (r 2) ([(r 2 + 8#64, k), (i + 24#64, 24), (i + 56#64, 8), (v, 32)] ++
        ((p, n) :: (hs ++ cs))) (8 * l.length) m (renew m v d l.length (tipNodes m a l.length)) ∧
      LockAt (renew m v d l.length (tipNodes m a l.length)) (i + 24#64) 0#64 0#64 0#64 ∧
      readLE (renew m v d l.length (tipNodes m a l.length)) v 4 = 0#64 ∧
      (∀ s ∈ (next m, 8 * l.length) :: (hs ++ cs), Fresh (program serve) m
        (renew m v d l.length (tipNodes m a l.length)) ((p, n) :: (hs ++ cs)) s) ∧
      Away (next m, 8 * l.length) (hs ++ cs) ∧
      indexMaps.marks (renew m v d l.length (tipNodes m a l.length))
        (readLE (renew m v d l.length (tipNodes m a l.length)) (i + 56#64) 8) hs ∅ ∧
      ViewIn (program serve) S (renew m v d l.length (tipNodes m a l.length)) v (next m) a l.length
        l ∧ Owned access.readable access.writable 8 (next m, 8 * l.length) := by
  obtain ⟨some, shown, ⟨s, mem, part⟩, xs, links, -⟩ := marks
  obtain ⟨-, meet₁, meet₂, far, -⟩ := ready.separate
  have used : ∀ s ∈ hs ++ cs, ∀ x, Hits s x →
      heap.live m x ∧ ¬heap.records x ∧ access.writable x := by
    intro s mem x hit
    have held := ready.shown s (List.mem_append_right _ (.tail _ mem)) x hit
    exact ⟨held.live, held.user, (able s (.tail _ mem) x hit).1⟩
  have there : s ∈ ks ++ (p, n) :: (hs ++ cs) :=
    List.mem_append_right ks (.tail _ (List.mem_append_left _ mem))
  have kept (s : Word × Nat) (one : s ∈ [(r 2 + 8#64, k), (i + 24#64, 24), (i + 56#64, 8),
      (v, 32)]) (x : Word) (hit : Hits s x) : heap.live m x ∧ ¬heap.records x :=
    ⟨(ready.held s one x hit).live, (ready.held s one x hit).user⟩
  have can : Renewable m v d l.length :=
    ⟨room, fun x hit => ⟨(kept (v, 32) (by simp) x hit).1, (kept (v, 32) (by simp) x hit).2,
      (ready.able (v, 32) (by simp) x hit).1⟩, fun x hit =>
        used s (List.mem_append_left _ mem) x (part x hit), fun x hit other =>
          far s there x hit (part x other)⟩
  have grows : Grows (r 2) ([(r 2 + 8#64, k), (i + 24#64, 24), (i + 56#64, 8), (v, 32)] ++
      ((p, n) :: (hs ++ cs))) (8 * l.length) m (renew m v d l.length (tipNodes m a l.length)) :=
    renew_grows can ⟨_, by simp, .refl⟩ ⟨s, by simp [mem], part⟩
  have old (s : Word × Nat) (live : ∀ x, Hits s x → heap.live m x ∧ ¬heap.records x)
      (one : Apart (v + 8#64, 24) s) (two : Apart (d, 8) s) :
      Same s m (renew m v d l.length (tipNodes m a l.length)) := fun x hit =>
    renew_old can (live x hit).1 (live x hit).2 (fun other => one x other hit) fun other =>
      two x other hit
  obtain ⟨one, two, three, four⟩ := renew_view (f := tipNodes m a l.length) can
  have fresh := renew_fresh (serve := serve) (f := tipNodes m a l.length)
    (old := (p, n) :: (hs ++ cs)) can
  have nodes := tipNodes_slots node ready.world.still fun i lt =>
    renew_byte (f := tipNodes m a l.length) can lt
  have inner : Part (v + 8#64, 24) (v, 32) := by region
  have front : Part (v, 4) (v, 32) := by region
  generalize renew m v d l.length (tipNodes m a l.length) = out at *
  refine ⟨grows, ?_, ?_, ?_, ?_, ?_, ⟨node, one, two, three, le_rfl, nodes⟩,
    take_owned 8 rfl can.whole⟩
  · exact lock.same (old _ (kept _ (by simp)) (fun x hit other => meet₁ (v, 32) (by simp) x other
      (inner x hit)) fun x hit other => meet₁ s (.tail _ (.tail _ there)) x other (part x hit))
  · exact ((old (v, 4) (fun x hit => kept (v, 32) (by simp) x (front x hit)) (by region)
      fun x hit other => far s there x (front x other) (part x hit)).read .refl).trans free
  · refine List.forall_mem_cons.mpr ⟨fresh, fun s mem x hit => ?_⟩
    obtain ⟨live, plain, write⟩ := used s mem x hit
    exact ⟨write, plain, grows.live x live, fun _ => ⟨s, .tail _ mem, hit⟩⟩
  · exact fun s mem => next_apart can fun x hit => (used s mem x hit).1
  · rw [(old (i + 56#64, 8) (kept _ (by simp)) (fun x hit other => meet₂ (v, 32) (by simp) x other
      (inner x hit)) fun x hit other => meet₂ s (.tail _ there) x other (part x hit)).read .refl,
      set]
    exact ⟨some, shown, ⟨s, mem, part⟩, [], four, rfl⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
