import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.NewBox
import BtcLean.Impl.ISA.RV64.Chain.Go.Rows

/-!
  # The new btcutil.Tx structures of a block

  The method Transactions allocates an array of pointers and one structure for each
  transaction.

  Checked claims:
  * `NewBox.same`: a structure stays one while nobody writes it.
  * `NewBoxes.cons`: one more structure in front of the others.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The ranges of these structures. -/
def boxRanges (bs : List Word) : List (Word × Nat) := bs.map fun b => (b, 64)

/-- The memory `heap` has structures for the transactions at `bs`. They are new since the
memory `m`. The array at `e` points to them. -/
structure NewBoxes (G : Program) (S : Given) (m heap : Memory) (e : Word) (bs : List Word)
    (txs : List Tx) : Prop where
  /-- The pointers. -/
  slots : ∀ i (lt : i < bs.length), readLE heap (e + BitVec.ofNat 64 (8 * i)) 8 = bs[i]
  /-- The structures are new. -/
  fresh : ∀ s ∈ boxRanges bs, Fresh G m heap [] s
  /-- They can be written. -/
  cells : ∀ b ∈ bs, Owned G.p.readable G.p.writable 8 (b, 64)
  /-- They do not overlap. -/
  apart : (boxRanges bs).Pairwise Apart
  /-- Their values. -/
  boxes : List.Forall₂ (NewBox G S heap) bs txs

variable {G : Program} {S : Given} {m mid heap : Memory} {b e : Word} {bs : List Word} {tx : Tx}
  {txs : List Tx}

/-- No structures. -/
theorem NewBoxes.nil : NewBoxes G S m heap e [] [] where
  slots _ lt := nomatch lt
  fresh _ mem := nomatch mem
  cells _ mem := nomatch mem
  apart := .nil
  boxes := .nil

/-- A structure that nobody writes stays the same. -/
theorem NewBox.same (h : NewBox G S mid b tx) (same : Same (b, 64) mid heap) :
    NewBox G S heap b tx := by
  have read {o : Word} (part : Part (b + o, 8) (b, 64)) :
      readLE heap (b + o) 8 = readLE mid (b + o) 8 :=
    read_agree fun x hit => same x (part x hit)
  have first : readLE heap b 8 = readLE mid b 8 :=
    read_agree fun x hit => same x ((show Part (b, 8) (b, 64) by region) x hit)
  obtain ⟨msg, id, wid, flag, raw⟩ := h
  refine ⟨by rwa [first], ?_, ?_, ?_, ?_⟩
  · rwa [read (by region)]
  · rwa [read (by region)]
  · rwa [read (by region)]
  · rwa [read (o := 40#64) (by region), read (o := 48#64) (by region),
      read (o := 56#64) (by region)]

/-- One more structure. It was complete in the memory `mid`, and the others are new since
then. -/
theorem NewBoxes.cons (h : NewBoxes G S mid heap (e + 8#64) bs txs) (one : NewBox G S mid b tx)
    (new : Fresh G m mid [] (b, 64)) (cells : Owned G.p.readable G.p.writable 8 (b, 64))
    (live : ∀ x, G.heap.live m x → G.heap.live mid x)
    (live' : ∀ x, G.heap.live mid x → G.heap.live heap x)
    (slot : readLE heap e 8 = b) (same : Same (b, 64) mid heap) :
    NewBoxes G S m heap e (b :: bs) (tx :: txs) where
  slots i lt := by
    cases i with
    | zero => simpa using slot
    | succ i =>
      have := h.slots i (by simpa using lt)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at this
      simpa using this
  fresh := List.forall_mem_cons.mpr
    ⟨fun x hit => ⟨(new x hit).1, (new x hit).2.1, live' x (new x hit).2.2.1, (new x hit).2.2.2⟩,
      fun s mem x hit => ⟨(h.fresh s mem x hit).1, (h.fresh s mem x hit).2.1,
        (h.fresh s mem x hit).2.2.1, fun old => (h.fresh s mem x hit).2.2.2 (live x old)⟩⟩
  cells := List.forall_mem_cons.mpr ⟨cells, h.cells⟩
  apart := .cons (fun s mem x hit other => by
    obtain ⟨_, bad, _⟩ := (h.fresh s mem x other).2.2.2 (new x hit).2.2.1
    cases bad) h.apart
  boxes := .cons (one.same same) h.boxes

end BtcLean.Impl.ISA.RV64.Go
