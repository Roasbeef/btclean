import BtcLean.Impl.ISA.X86.Chain.Disconnect.Walk

/-!
# The registers and the frame in the loop over the outputs

Checked claims:

* `OutState.copied`: the words of the loop survive a step that leaves them alone.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (Spells)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The loop over the outputs of one transaction, with the output `o` in work. The transaction
is at `t`, its outputs at `ob` and its hash is `hash`. `cb` tells whether it is the coinbase.
The loops over the transactions have their counters in `w16` and `w24`. -/
structure OutState (r : Nat → Word) (t : Word) (cb : Bool) (o : Nat) (w16 w24 : Word)
    (hash : List UInt8) (u : Nat → Word) (m : Memory) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 456#64
  /-- The frame pointer. -/
  u5 : u 5 = r 4 - 8#64
  /-- The transaction. -/
  u12 : u 12 = t
  /-- The result so far is clean. -/
  u13 : (u 13).setWidth 8 = 1#8
  /-- The factor that divides by five. -/
  u14 : u 14 = 14757395258967641293#64
  /-- Whether this is the coinbase. -/
  u15 : u 15 = if cb then 1#64 else 0#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The number of the output. -/
  slot : readLE m (r 4 - 400#64) 8 = BitVec.ofNat 64 o
  /-- The offset of the transaction. -/
  outer : readLE m (r 4 - 416#64) 8 = w16
  /-- The offset of its undo data. -/
  row : readLE m (r 4 - 448#64) 8 = w24
  /-- The hash of the transaction. -/
  hash : Spells (r 4 - 232#64) hash m

variable {r u v : Nat → Word} {t w16 w24 : Word} {cb : Bool} {o : Nat} {hash : List UInt8}
  {m heap : Memory}

/-- The state after a callee, which has kept these registers. -/
theorem OutState.copied (h : OutState r t cb o w16 w24 hash u m)
    (kept : Keeps [5, 12, 13, 14, 15] v u) (sp : v 4 = r 4 - 456#64) (df : Forward v)
    (low : Copy m heap (r 4 - 456#64) (r 4 - 456#64) 64)
    (high : Copy m heap (r 4 - 232#64) (r 4 - 232#64) 32) (short : hash.length ≤ 32) :
    OutState r t cb o w16 w24 hash v heap := by
  obtain ⟨-, u5, u12, u13, u14, u15, -, slot, outer, row, spells⟩ := h
  have at_ (i : Nat) (mem : i ∈ [5, 12, 13, 14, 15]) : v i = u i := kept i mem
  refine ⟨sp, (at_ 5 (by decide)).trans u5, (at_ 12 (by decide)).trans u12,
    by rw [at_ 13 (by decide)]; exact u13, (at_ 14 (by decide)).trans u14,
    (at_ 15 (by decide)).trans u15, df, by rv_fact, by rv_fact, by rv_fact, fun i lt => ?_⟩
  rw [high i (by omega)]
  exact spells i lt

end BtcLean.Impl.ISA.X86.Chain
