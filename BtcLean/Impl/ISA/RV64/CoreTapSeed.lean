import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.RV64.HasherEnv

/-!
  # Copies of a global hash context on RV64

  The compiler copies the 104 bytes of a global context in three rounds of
  four words and one more word. All tagged hash functions use the same code
  with different addresses, so one tactic follows it.

  Checked claims:
  * A frame store leaves a caller word unchanged.
  * Each word of the global context can be loaded.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open Eval.WitnessHash (below)
open Hasher
open StackBlock (spots)

variable {R : Routine} {p : Permissions} {sp a base : Word} {k : Nat}

/-- A frame store leaves a caller word unchanged. -/
theorem skip (h : Foreign R p sp a k) {heap : Memory} {o v : Word} {n : Nat}
    (fit : (o - below.1).toNat + n ≤ R.size) :
    readLE (storeLE n heap (sp + o) v) a k = readLE heap a k := by
  have clear := h.2.clear (os := [(o, n)]) (by simpa [StackBlock.Within] using fit)
  exact DisjointRead.read_store (clear (sp + o, n) (by simp [spots])) heap v

/-- One word of a context at a fixed distance from the code. -/
theorem word_ (h : Foreign R p sp (base + BitVec.ofNat 64 k) 104) (o : Nat)
    (fits : o + 8 ≤ 104) : Foreign R p sp (base + BitVec.ofNat 64 (k + o)) 8 := by
  have := h.field o 8 fits
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

/-- An aligned word of a caller range can be loaded. -/
theorem access (h : Foreign R p sp a 8) (even : a.toNat % 8 = 0) : DataAccess p.readable a 8 :=
  ⟨even, h.1⟩

/-- Follow the copy of a global context to the frame, from its first load to
its last store. The first names are those of `rv_store`. The source is a
caller range at a fixed distance `k` from the entry. -/
scoped macro "rv_seed " env:ident code:ident ex:ident base:ident image:ident source:ident " with "
    "[" facts:ident,* "]" : tactic =>
  `(tactic|
    (have w0 := word_ $source 0 (by decide)
     have w1 := word_ $source 8 (by decide)
     have w2 := word_ $source 16 (by decide)
     have w3 := word_ $source 24 (by decide)
     have w4 := word_ $source 32 (by decide)
     have w5 := word_ $source 40 (by decide)
     have w6 := word_ $source 48 (by decide)
     have w7 := word_ $source 56 (by decide)
     have w8 := word_ $source 64 (by decide)
     have w9 := word_ $source 72 (by decide)
     have w10 := word_ $source 80 (by decide)
     have w11 := word_ $source 88 (by decide)
     have w12 := word_ $source 96 (by decide)
     simp only [Nat.reduceAdd] at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
     refine ⟨access w0 (by decide), access w1 (by decide), access w2 (by decide),
       access w3 (by decide), ?_⟩
     rv_store $env $code $ex $base $image with [$facts,*]
     simp only [BitVec.reduceNeg, BitVec.reduceAdd]
     rv_window $code $ex
     refine ⟨access w4 (by decide), access w5 (by decide), access w6 (by decide),
       access w7 (by decide), ?_⟩
     simp (disch := decide) only [skip w4, skip w5, skip w6, skip w7]
     rv_store $env $code $ex $base $image with [$facts,*]
     simp only [BitVec.reduceNeg, BitVec.reduceAdd]
     rv_window $code $ex
     refine ⟨access w8 (by decide), access w9 (by decide), access w10 (by decide),
       access w11 (by decide), ?_⟩
     simp (disch := decide) only [skip w8, skip w9, skip w10, skip w11]
     rv_store $env $code $ex $base $image with [$facts,*]
     rv_window $code $ex
     refine ⟨access w12 (by decide), ?_⟩
     simp (disch := decide) only [skip w12]))

/-- Follow one store to the frame. The names are those of `rv_store`. The
block goes on up to the next access. -/
scoped macro "rv_tap_put " env:ident code:ident ex:ident base:ident image:ident " with "
    "[" facts:ident,* "]" : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
     refine Env.put $env $code (by decide) ?_
     clear $code
     intro $code:ident
     replace $code : BtcLean.Impl.Btcd.RiscV.Text.Mapped $base $image _ := $code
     rv_window $code $ex))

/-- Take a state at a known offset of a routine apart. The first names are
the point, the environment, the state, the entry and the linked bytes. Then
come the registers, the memory, the stack pointer, the live registers, the
changes so far, the mapped code and the access to it. -/
scoped macro "rv_tap_open " h:ident env:ident t:ident base:ident image:ident " as " r:ident
    mem:ident top:ident kept:ident change:ident code:ident ex:ident : tactic =>
  `(tactic|
    (obtain ⟨pc, $r:ident, $mem:ident⟩ := $t
     obtain ⟨at_, $top:ident, $kept:ident, $change:ident⟩ := $h
     replace at_ : pc = _ := at_
     subst at_
     replace $top : $r 2 = _ := $top
     replace $kept : ∀ j ∈ CoreSha.saved, $r j = _ := $kept
     have $code:ident : BtcLean.Impl.Btcd.RiscV.Text.Mapped $base $image $mem :=
       Env.text $env |>.1
     have $ex:ident := Env.text $env |>.2))

end BtcLean.Impl.ISA.RV64.CoreTap
