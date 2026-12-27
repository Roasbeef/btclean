import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Enter
import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Finish

/-!
# Core's count of the operations of a redeem script on x86-64

`CScript::GetSigOpCount(const CScript& scriptSig) const` gives the signature
operations that a pay-to-script-hash input adds.

Checked claims:

* `leads_redeemSigOpCount`: the machine code returns the count of the Lean rule
  `payToScriptHashSigOpCount`. It returns every block that it gets.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r : Nat → Word}
  {f : Flags} {lock sig : List UInt8} {m : Memory}

/-- `CScript::GetSigOpCount(const CScript& scriptSig)` counts the operations of
the redeem script. -/
theorem leads_redeemSigOpCount (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m) (cover : lib.Covers (heapLibrary (native H)))
    (site : RedeemSite p H r lock sig m) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase, r, f, m, fs⟩ (RedeemBack H r f fs lock sig m) := by
  refine (redeemStart host code callees site).bind ?_
  rintro ⟨_, u, g, heap, _⟩ (done | ⟨hash, rfl, rfl, u4, u3, df, kept, frame, old⟩)
  · exact .done done
  dsimp only at u4 u3 df kept frame old
  obtain ⟨s, text, place⟩ := site.sigAt.place
  refine from_there (redeemEnter host site frame old u4 u3 df kept text place)
    fun q g mid ⟨walk, q0, q6⟩ => ?_
  refine redeemLoop host cover site place walk q0 q6
    (fun t failed => redeemFail host cover site hash failed) ?_
  rintro w g out ⟨⟨w4, w3, w5, df, kept⟩, frame, data, ptr, b, c, walk⟩
  have length := walk.length
  have count := walk.count
  rw [List.length_nil, Nat.add_zero] at length
  refine from_there (redeemPlace host cover site frame w4 df kept (Nat.sub_le _ _) length walk.held)
    fun q g mid ⟨d, placed, q0, q12, q2⟩ => ?_
  refine from_there (redeemCopy host site length placed q0 q12 q2)
    fun q g mid ⟨placed, script⟩ => ?_
  refine (redeemCount host cover site length placed script).bind fun t now =>
    redeemEnd host cover site (by omega) ?_ now
  rw [payToScriptHashSigOpCount, ite_eq_left hash, count, pushOnlyLastData]

end BtcLean.Impl.ISA.X86.Chain
