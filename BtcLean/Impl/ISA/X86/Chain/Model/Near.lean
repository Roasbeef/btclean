import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.NetworkAt
import BtcLean.Impl.ISA.X86.Chain.Model.Program

/-!
  # Inputs with canonical addresses

  The theorems about the layout of bytes give objects that the simple program for
  RV64 can read. If all inputs have canonical addresses, then the program for
  x86-64 can read them, too.

  Checked claims:
  * `near_shown`: an input can be read.
  * `near_text`, `near_big`, `near_params`, `near_network`, `near_node` and
    `near_chain`: so can a byte string, a big integer, the parameters of a network, a
    node and a chain.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (access)
open BtcLean.Impl.ISA.RV64.Go (Given Text BigAt NetworkAt ParamsAt NodeAt ChainAt)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go Wide

/-- All inputs have canonical addresses. -/
def Near (S : Given) : Prop := ∀ x, S.I x → Canonical x

variable {serve : Word → State → State} {other : Word → Btcd.RiscV.State → Btcd.RiscV.State}
  {S : Given} {a d : Word} {al len cap n : Nat} {z : Int} {bytes : List UInt8} {s : Word × Nat}
  {p : PowParams} {x : BlockHeader} {l : List BlockHeader}

/-- An input can be read. -/
theorem near_shown (near : Near S) (own : Within S.I s) (h : Shown access.readable al s) :
    Shown (reads access) al s :=
  Low.shown (fun x hit => near x (own x hit)) h

/-- A byte string can be read. -/
theorem near_text (near : Near S) (h : Text (RV64.Chain.Model.program other) S a bytes) :
    Text (program serve).base S a bytes :=
  ⟨near_shown near h.own h.shown, h.own, h.value⟩

/-- A big integer can be read. -/
theorem near_big (near : Near S)
    (h : BigAt (RV64.Chain.Model.program other) S a d len cap z) :
    BigAt (program serve).base S a d len cap z :=
  ⟨near_shown near h.own h.shown, near_shown near h.inner h.words, h.own, h.inner, h.value, h.few⟩

/-- The parameters of a network can be read. -/
theorem near_params (near : Near S) (h : ParamsAt (RV64.Chain.Model.program other) S a p) :
    ParamsAt (program serve).base S a p where
  shown := near_shown near h.own h.shown
  own := h.own
  limit := by
    obtain ⟨d, len, cap, big⟩ := h.limit
    exact ⟨d, len, cap, near_big near big⟩
  bits := h.bits
  fixed := h.fixed
  first := h.first
  timespan := h.timespan
  minimum := h.minimum
  late := h.late
  small := h.small
  long := h.long

/-- A node can be read. Its status may change, so the statement has its range. -/
theorem near_node (near : Near S) (low : Low (a, 120))
    (h : NodeAt (RV64.Chain.Model.program other) S a x n) :
    NodeAt (program serve).base S a x n where
  some := h.some
  shown := low.shown h.shown
  own := h.own
  hash := near_text near h.hash
  height := h.height
  low := h.low
  version := h.version
  bits := h.bits
  nonce := h.nonce
  time := h.time
  root := near_text near h.root

/-- The parameters of the difficulty can be read. The object may have other fields that
change. -/
theorem near_network {k : Nat} (near : ∀ x, S.I x → x.toNat < k)
    (h : NetworkAt (RV64.Chain.Model.program other) S a p) (small : k ≤ 2 ^ 46 := by decide) :
    NetworkAt (program serve).base S a p where
  shown := Low.shown (fun x hit => by
    have first := near (a + 48#64) (h.field _ (by
      change (a + 48#64 - (a + 48#64)).toNat < 8
      simp))
    have fits : a.toNat + 128 ≤ 2 ^ 64 := h.shown.2.1
    have hit : (x - a).toNat < 128 := hit
    change x.toNat < 2 ^ 47
    bv_omega) h.shown
  field := h.field
  own := h.own
  params :=
    near_params (fun x own => lt_of_lt_of_le (near x own) (small.trans (by decide))) h.params
  least := h.least
  most := h.most
  interval := h.interval
  some := h.some
  few := h.few

/-- A chain can be read. -/
theorem near_chain {k : Nat} (near : ∀ x, S.I x → x.toNat < k)
    (h : ChainAt (RV64.Chain.Model.program other) S a l) (small : k ≤ 2 ^ 46 := by decide) :
    ChainAt (program serve).base S a l := by
  have wide : Near S := fun x own => lt_of_lt_of_le (near x own) (small.trans (by decide))
  induction l generalizing a with
  | nil => exact h
  | cons h l ih =>
    obtain ⟨node, rest, skip, d, len, cap, work⟩ := h
    refine ⟨near_node wide (fun x hit => ?_) node, ih rest, skip, d, len, cap, near_big wide work⟩
    have first := near a (node.own a (by change (a - a).toNat < 112; simp))
    have hit : (x - a).toNat < 120 := hit
    change x.toNat < 2 ^ 47
    bv_omega

end BtcLean.Impl.ISA.X86.Chain.Model
