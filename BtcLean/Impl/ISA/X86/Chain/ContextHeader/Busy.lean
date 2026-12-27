import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Frame
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The registers during the contextual header checks of Core on x86-64

  Checked claims:
  * `Busy.keeps`: only the listed registers matter.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Branch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame between two checks. The parameters are at `a`, and the header gets
the height `n`. -/
structure Busy (p : Permissions) (fs a : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop extends Frame p fs r m u heap where
  /-- The state. -/
  u3 : u 3 = r 6
  /-- The manager. -/
  u12 : u 12 = r 1
  /-- The entry of the previous block. -/
  u13 : u 13 = r 8
  /-- The header. -/
  u15 : u 15 = r 7
  /-- The height. -/
  height : readLE heap (r 4 - 764#64) 4 = BitVec.ofNat 64 n
  /-- The parameters. -/
  params : readLE heap (r 4 - 792#64) 8 = a

variable {p : Permissions} {fs a : Word} {n : Nat} {r u w : Nat → Word} {m heap : Memory}

/-- The other registers do not matter. -/
theorem Busy.keeps (h : Busy p fs a n r m u heap) (same : Keeps [3, 4, 5, 12, 13, 15] w u)
    (df : Forward w) : Busy p fs a n r m w heap := by
  obtain ⟨⟨code, u4, u5, _, link, s5, s15, s14, s13, s12, s3, sg⟩, u3, u12, u13, u15, height,
    params⟩ := h
  refine ⟨⟨code, ?_, ?_, df, link, s5, s15, s14, s13, s12, s3, sg⟩, ?_, ?_, ?_, ?_, height,
    params⟩ <;> x_fact

/-- The run is `o` bytes behind the start of the function, and only the stack has
changed since the memory `m`. -/
abbrev Midway (p : Permissions) (fs : Word) (H : Heap (UserData p)) (P : HeaderChainParams)
    (a : Word) (x last : BlockHeader) (rest : Branch) (r : Nat → Word) (m : Memory)
    (o : Word) : State → Prop :=
  Reached (coreAMD64ContextualCheckBlockHeaderBase + o) fs fun u heap =>
    Busy p fs a (rest.length + 1) r m u heap ∧ Site p H P a x last rest r heap ∧
      Changes [(r 4 - 17208#64, 17208)] m heap ∧ Frozen (user p) m heap

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
