import BtcLean.Impl.ISA.RV64.Chain.ContextVerdict
import BtcLean.Impl.ISA.RV64.Chain.SanityVerdict

/-!
  # The reasons why btcd refuses a header

  The function maybeAcceptBlockHeader returns an error for a header without a
  known valid parent, for a block that is known to be invalid, and for a header
  that breaks a rule. The status of a block has the bit 4 if the block itself is
  invalid and the bit 8 if a block below it is.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus

/-- btcd refuses the header `h` with this code. The chain that ends with the
block `H` is `T H`, and its status is `status H`. The codes 40, 41 and 44 are
ErrPreviousBlockUnknown, ErrInvalidAncestorBlock and ErrKnownInvalidBlock. -/
inductive HeaderRefusal (P : HeaderChainParams) (fast check skip : Bool) (times : Nat → Prop)
    (good : Nat → Hash256 → Bool) (last : Option Nat → Prop) (T : Hash256 → List BlockHeader)
    (status : Hash256 → BitVec 64) (h : BlockHeader) : Nat → Prop
  /-- The parent is unknown. -/
  | orphan (none : T h.prevBlockHash = []) :
    HeaderRefusal P fast check skip times good last T status h 40
  /-- The parent is invalid. -/
  | parent (some : T h.prevBlockHash ≠ []) (bad : status h.prevBlockHash &&& 12#64 ≠ 0#64) :
    HeaderRefusal P fast check skip times good last T status h 41
  /-- The block is known to be invalid. -/
  | broken (some : T h.hash ≠ []) (bad : status h.hash &&& 4#64 ≠ 0#64) :
    HeaderRefusal P fast check skip times good last T status h 44
  /-- The block is known to come after an invalid block. -/
  | descends (some : T h.hash ≠ []) (bad : status h.hash &&& 8#64 ≠ 0#64) :
    HeaderRefusal P fast check skip times good last T status h 41
  /-- The header alone breaks a rule. -/
  | sanity (c : Nat) (bad : SanityVerdict P.pow.powLimit h check times (some c)) :
    HeaderRefusal P fast check skip times good last T status h c
  /-- It breaks a rule about the headers before it. -/
  | context (c : Nat) (bad : ContextVerdict P fast skip (.onTop (T h.prevBlockHash) h)
      (good (T h.prevBlockHash).length h.hash) last (some c)) :
    HeaderRefusal P fast check skip times good last T status h c

end BtcLean.Impl.ISA.RV64.Chain
