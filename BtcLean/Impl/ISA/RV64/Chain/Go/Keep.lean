import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt

/-!
  # Inputs that a caller adds to those of a run

  A caller fills in an object and then never changes it. For the functions that
  it calls later, the object is an input like all others.

  Checked claims:
  * `Extends.chain`: a chain stays a chain when more inputs come.
  * `extends_keep`: the inputs of a run and new ranges give more inputs.
  * `keep_within`: the new ranges are inputs.
  * `extends_more`: larger ranges in a later memory give more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- All inputs of `S` are inputs of `S'` with the same values. -/
structure Extends (S S' : Given) : Prop where
  /-- No input is lost. -/
  sub : ∀ x, S.I x → S'.I x
  /-- The values are the same. -/
  same : Still S.I S.start S'.start

/-- The inputs of `S` and the ranges `rs` with their values in `heap`. -/
def Given.keep (S : Given) (heap : Memory) (rs : List (Word × Nat)) : Given where
  I x := S.I x ∨ ∃ r ∈ rs, Hits r x
  start := heap

variable {G : Program} {S S' : Given} {heap : Memory} {rs : List (Word × Nat)} {a d : Word}
  {r : Word × Nat} {h : BlockHeader} {l : List BlockHeader} {n len cap : Nat} {z : Int}
  {bytes : List UInt8}

/-- The inputs of a run are still inputs. -/
theorem extends_keep (still : Still S.I S.start heap) : Extends S (S.keep heap rs) :=
  ⟨fun _ => .inl, still⟩

/-- The new ranges are inputs. -/
theorem keep_within (mem : r ∈ rs) : Within (S.keep heap rs).I r := fun _ hit =>
  .inr ⟨r, mem, hit⟩

/-- Larger ranges in a later memory give more inputs. -/
theorem extends_more {later : Memory} {qs : List (Word × Nat)} (still : Still S.I S.start heap)
    (still' : Still S.I S.start later) (sub : Covered rs qs) (same : ∀ s ∈ rs, Same s heap later) :
    Extends (S.keep heap rs) (S.keep later qs) where
  sub x own := own.imp_right fun ⟨s, mem, hit⟩ => by
    obtain ⟨q, one, part⟩ := sub s mem
    exact ⟨q, one, part x hit⟩
  same x own := own.elim (fun own => (still' x own).trans (still x own).symm)
    fun ⟨s, mem, hit⟩ => same s mem x hit

/-- A range of inputs. -/
theorem Extends.within (e : Extends S S') (own : Within S.I r) : Within S'.I r := fun x hit =>
  e.sub x (own x hit)

/-- The value of an input. -/
theorem Extends.read (e : Extends S S') (own : Within S.I (a, n)) :
    readLE S'.start a n = readLE S.start a n := read_agree fun x hit => e.same x (own x hit)

/-- An input that is a byte string. -/
theorem Extends.text (e : Extends S S') (h : Text G S a bytes) : Text G S' a bytes :=
  ⟨h.shown, e.within h.own, h.bytes e.same⟩

/-- An input that is a big integer. -/
theorem Extends.big (e : Extends S S') (h : BigAt G S a d len cap z) :
    BigAt G S' a d len cap z :=
  ⟨h.shown, h.words, e.within h.own, e.within h.inner,
    h.value.same (fun x hit => e.same x (h.own x hit)) (fun x hit => e.same x (h.inner x hit)),
    h.few⟩

/-- An input that is a block node. -/
theorem Extends.node (e : Extends S S') (node : NodeAt G S a h n) : NodeAt G S' a h n where
  some := node.some
  shown := node.shown
  own := e.within node.own
  hash := e.text node.hash
  height := (e.read (node.own.part (by region))).trans node.height
  low := node.low
  version := (e.read (node.own.part (by region))).trans node.version
  bits := (e.read (node.own.part (by region))).trans node.bits
  nonce := (e.read (node.own.part (by region))).trans node.nonce
  time := (e.read (node.own.part (by region))).trans node.time
  root := e.text node.root

/-- The walk along the parents stays the same. -/
theorem Extends.back (e : Extends S S') (chain : ChainAt G S a l) {k : Nat} (le : k ≤ l.length) :
    back S' a k = back S a k := by
  induction k generalizing a l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => cases le
    | cons head rest =>
      rw [Go.back, Go.back, e.read (chain.1.own.part (by region))]
      exact ih chain.2.1 (Nat.le_of_succ_le_succ le)

/-- An input that is a chain. -/
theorem Extends.chain (e : Extends S S') (chain : ChainAt G S a l) : ChainAt G S' a l := by
  induction l generalizing a with
  | nil => exact chain
  | cons head rest ih =>
    obtain ⟨node, up, skip, d, len, cap, work⟩ := id chain
    refine ⟨e.node node, ?_, ?_, d, len, cap, ?_⟩
    · rw [e.read (node.own.part (by region))]
      exact ih up
    · rw [e.read (node.own.part (by region)), e.back chain (by simp; omega)]
      exact skip
    · rw [e.read (node.own.part (by region))]
      exact e.big work

end BtcLean.Impl.ISA.RV64.Go
