import BtcLean.Impl.ISA.RV64.Chain.Go.Slots

/-!
  # A view of a block chain that can change

  A `ViewAt` is an input of a function. The functions that change a view get
  this form, which speaks about the current memory.

  Checked claims:
  * `ViewIn.at_`: once no function changes the view any more, it is an input.
  * `ViewIn.same`: the view stays while its memory does.
  * `ViewIn.old`: the array of the old view and zeros above it.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The object at `v` has the nodes of the chain with the headers `l`. The last
block has the node `t`. The nodes are in the array at `p`, which has room for
`cap` of them. -/
structure ViewIn (G : Program) (S : Given) (m : Memory) (v p t : Word) (cap : Nat)
    (l : List BlockHeader) : Prop where
  /-- The chain. -/
  chain : ChainAt G S t l
  /-- The array. -/
  data : readLE m (v + 8#64) 8 = p
  /-- It has one element for each block. -/
  size : readLE m (v + 16#64) 8 = BitVec.ofNat 64 l.length
  /-- Its capacity. -/
  room : readLE m (v + 24#64) 8 = BitVec.ofNat 64 cap
  /-- The elements fit into it. -/
  fits : l.length ≤ cap
  /-- The nodes are in the order of their heights. -/
  nodes : Slots m p l.length fun k => back S t (l.length - 1 - k)

variable {G : Program} {S : Given} {m : Memory} {v p t : Word} {cap : Nat} {l : List BlockHeader}

/-- The elements of the view, and zeros above them. -/
def oldNodes (S : Given) (t : Word) (l : List BlockHeader) (k : Nat) : Word :=
  if k < l.length then back S t (l.length - 1 - k) else 0#64

/-- The array has these elements. -/
theorem ViewIn.old (h : ViewIn G S m v p t cap l) : Slots m p l.length (oldNodes S t l) :=
  h.nodes.of fun _ lt => (ite_eq_left lt).symm

/-- Unchanged memory keeps the view. -/
theorem ViewIn.same {heap : Memory} (h : ViewIn G S m v p t cap l)
    (one : Same (v + 8#64, 24) m heap) (two : Same (p, 8 * cap) m heap) :
    ViewIn G S heap v p t cap l where
  chain := h.chain
  data := (one.read (by region)).trans h.data
  size := (one.read (by region)).trans h.size
  room := (one.read (by region)).trans h.room
  fits := h.fits
  nodes := h.nodes.same fun x hit => two x (words_part p h.fits x hit)

/-- More inputs keep the view. -/
theorem Extends.viewIn {S' : Given} (e : Extends S S') (h : ViewIn G S m v p t cap l) :
    ViewIn G S' m v p t cap l :=
  { h with
    chain := e.chain h.chain
    nodes := h.nodes.of fun _ _ => (e.back h.chain (by omega)).symm }

/-- If one element belongs to another chain, then so do all below it. -/
theorem old_below {t' : Word} {l' : List BlockHeader} {j k : Nat} (lt : j < l'.length)
    (some : oldNodes S t l j ≠ 0#64) (same : oldNodes S t l j = back S t' (l'.length - 1 - j))
    (le : k ≤ j) : oldNodes S t l k = back S t' (l'.length - 1 - k) := by
  unfold oldNodes at *
  split_ifs at some same with low
  · rw [ite_eq_left (by omega), show l.length - 1 - k = l.length - 1 - j + (j - k) by omega,
      show l'.length - 1 - k = l'.length - 1 - j + (j - k) by omega, back_add, back_add, same]
  · exact absurd rfl some

/-- The view as an input. -/
theorem ViewIn.at_ (h : ViewIn G S m v p t cap l) (still : Still S.I S.start m)
    (shown : Shown G.p.readable 8 (v + 8#64, 24))
    (words : Shown G.p.readable 8 (p, 8 * cap)) :
    ViewAt G (S.keep m [(v + 8#64, 24), (p, 8 * cap)]) v t l := by
  have e : Extends S (S.keep m [(v + 8#64, 24), (p, 8 * cap)]) := extends_keep still
  have fits := h.fits
  refine ⟨e.chain h.chain, shown, keep_within (.head _), h.size, ?_, ?_, fun k lt => ?_⟩
  · change Shown G.p.readable 8 (readLE m (v + 8#64) 8, 8 * l.length)
    rw [h.data]
    exact words_shown words fits
  · change Within _ (readLE m (v + 8#64) 8, 8 * l.length)
    rw [h.data]
    exact fun x hit => keep_within (.tail _ (.head _)) x (lt_of_lt_of_le hit (by dsimp only; omega))
  · change readLE m (readLE m (v + 8#64) 8 + _) 8 = _
    rw [h.data, e.back h.chain (by omega)]
    exact h.nodes k lt

end BtcLean.Impl.ISA.RV64.Go
