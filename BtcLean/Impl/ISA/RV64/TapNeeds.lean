import BtcLean.Impl.ISA.LeafBase
import BtcLean.Impl.ISA.RV64.LoopNeeds
import BtcLean.Impl.ISA.RV64.TapscriptCalls

/-!
  # What a tapscript needs in btcd's loop on RV64

  These premises come on top of those for a spend without a witness program. They are for
  the signature opcodes of the tapscript.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Taproot (CallTools checkCost)
open BtcLean.Script (SpendContext)

/-- The additional premises for a tapscript of the length `size`. The signature check may use
`deep` bytes of stack below the frame of an opcode, and a call of the runtime or of a package
may use `e` bytes. The services accept lengths up to `most` and take at most `fee` from the
heap. The other numbers are those of the premises for a spend. -/
structure TapNeeds (j : Job) (lib : Library) (spend : SpendContext) (annex : Option (List UInt8))
    (size cost inner deep e fee most : Nat) : Prop where
  /-- The transaction for the signature hash. -/
  base : ∀ I m, j.extra I m → LeafBase j.p I m j.pl.vm spend most
  /-- The code and the services of the signature check. -/
  calls : ∀ I m, j.extra I m → CallTools j.p lib j.H (deep - 480) I m e fee most
  /-- The BIP340 check allows the signature cache of the engine. -/
  cache : ∀ I m, j.extra I m →
    SigCache.TapCache j.p lib j.H e most fee (Seen j.p I) m (readLE m (j.pl.vm + 88) 8)
  /-- Address zero cannot be read. -/
  null : ¬j.p.readable 0
  /-- The runtime keeps its cache of type assertions valid. -/
  cached : ∀ m, j.H.charge 24 ≤ j.H.room m → writerAssert.Cached j.p j.H m
  /-- The stack covers the frames of the opcodes and all callees. -/
  stack : 8 ≤ e ∧ e + 568 ≤ deep ∧ 1280 + deep ≤ j.need
  /-- The heap for one signature check. The reserve for the check pays a part of it. -/
  price : ∀ ext, checkCost j.H fee ext annex + j.H.charge 1 ≤ inner + j.sign ∧
    j.H.charge 24 + checkCost j.H fee ext annex + j.H.charge 9 ≤ inner + j.sign
  /-- The heap for the other opcodes. -/
  fees : LoopFees j.H size j.grow cost inner j.fee

end BtcLean.Impl.ISA.RV64.Loop
