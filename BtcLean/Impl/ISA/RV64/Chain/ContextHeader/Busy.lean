import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Frame
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Site
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
  # The registers during the contextual header checks of Core on RV64

  Checked claims:
  * `Busy.keeps`: only the listed registers matter.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The frame between two checks. The parameters are at `a`, and the header gets
the height `n`. -/
structure Busy (p : Permissions) (lib : Library) (cell a : Word) (n : Nat) (r u : Nat → Word)
    (m : Memory) : Prop extends Frame p lib cell r u m where
  /-- The entry of the previous block. -/
  u9 : u 9 = r 14
  /-- The state. -/
  u18 : u 18 = r 11
  /-- The header. -/
  u19 : u 19 = r 10
  /-- The manager. -/
  u21 : u 21 = r 13
  /-- The parameters. -/
  u24 : u 24 = a
  /-- The height. -/
  height : readLE m (r 2 - 844#64) 4 = BitVec.ofNat 64 n

variable {p : Permissions} {lib : Library} {cell a : Word} {n : Nat} {r u w : Nat → Word}
  {m : Memory}

/-- The other registers do not matter. -/
theorem Busy.keeps (h : Busy p lib cell a n r u m)
    (same : Keeps [2, 3, 4, 9, 18, 19, 21, 23, 24, 26, 27] w u) : Busy p lib cell a n r w m := by
  obtain ⟨⟨host, code, u2, u23, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩, u9,
    u18, u19, u21, u24, height⟩ := h
  refine ⟨⟨host, code, ?_, ?_, ?_, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩, ?_, ?_,
    ?_, ?_, ?_, height⟩ <;> rv_fact

/-- The run is `o` bytes behind the start of the function, and only the stack has
changed since the memory `m`. -/
abbrev Midway (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : HeaderChainParams)
    (cell a : Word) (x last : BlockHeader) (rest : Branch) (r : Nat → Word) (m : Memory)
    (o : Word) : State → Prop :=
  Reached (coreRV64ContextualCheckBlockHeaderBase + o) fun u heap =>
    Busy p lib cell a (rest.length + 1) r u heap ∧ Site p H P a x last rest r heap ∧
      Changes [(r 2 - 17248#64, 17248)] m heap ∧ Frozen p m heap

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
