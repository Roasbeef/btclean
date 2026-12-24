import BtcLean.Impl.ISA.RV64.GoClassifyReply

/-!
  # The contract of errors.As for RV64 CHECKSIG

  The instructions of errors.As stay outside the proof. This contract takes
  their place. It covers only the two kinds of errors that the verifier
  constructor returns, and neither of them wraps another error.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The library runs every admitted call of errors.As to such a return. -/
def Classifies (p : Permissions) (lib : Library) (H : GoHeap) (E : Service) : Prop :=
  ∀ sp thread back tag value target s, ClassifyCall p H E sp thread back tag value target s →
    Served p lib (ClassifyReply H E sp thread back tag target s.mem) s

end BtcLean.Impl.ISA.RV64
