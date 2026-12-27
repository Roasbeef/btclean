import BtcLean.Impl.ISA.RV64.Chain.ContextVerdict
import BtcLean.Impl.ISA.RV64.Chain.SanityVerdict

/-!
  # The headers that btcd accepts

  The function maybeAcceptBlockHeader accepts a header if its parent is known
  and valid and if both groups of checks pass.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus

/-- btcd accepts the header `h`. The chain that ends with the block `H` is `T H`,
and its status is `status H`. The bits 4 and 8 of a status mark an invalid
block. -/
structure HeaderPass (P : HeaderChainParams) (fast check skip : Bool) (times : Nat → Prop)
    (good : Nat → Hash256 → Bool) (last : Option Nat → Prop) (T : Hash256 → List BlockHeader)
    (status : Hash256 → BitVec 64) (h : BlockHeader) : Prop where
  /-- The parent is known. -/
  known : T h.prevBlockHash ≠ []
  /-- It is valid. -/
  clean : status h.prevBlockHash &&& 12#64 = 0#64
  /-- The block is not known to be invalid. -/
  own : T h.hash ≠ [] → status h.hash &&& 12#64 = 0#64
  /-- The header alone breaks no rule. -/
  sanity : SanityVerdict P.pow.powLimit h check times none
  /-- It breaks no rule about the headers before it. -/
  context : ContextVerdict P fast skip (.onTop (T h.prevBlockHash) h)
    (good (T h.prevBlockHash).length h.hash) last none

end BtcLean.Impl.ISA.RV64.Chain
