import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Build
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Enter
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Finish

/-!
# Core's signature operations of a pay-to-script-hash input on RV64

`CScript::GetSigOpCount(const CScript& scriptSig)` counts the signature
operations that an input adds to its transaction. The function runs on the
script of the spent output. If that script is a pay-to-script-hash script, the
function takes the last push of the input as a script and counts its operations.

Checked claims:

* `leads_redeemSigOpCount`: the machine code returns the count of the Lean rule
  `payToScriptHashSigOpCount` and returns all blocks that it got.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {b cell d s : Word} {c spent : Nat} {lock sig data : List UInt8} {m heap : Memory}

/-- `CScript::GetSigOpCount(const CScript& scriptSig)` counts the operations of
the redeem script. -/
theorem leads_redeemSigOpCount (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (callees : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : RedeemSite p H r lock sig m) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase, r, m⟩ (RedeemBack H r lock sig m) := by
  refine (redeemStart host code callees site).bind ?_
  rintro ⟨pc, u, heap⟩ (done | ⟨hash, at_, u2, u8, u22, kept, saved, old⟩)
  · exact .done done
  dsimp only at at_ u2 u8 u22 kept saved old
  subst at_
  obtain ⟨s, text, place⟩ : ∃ s, BytesAt p s sig m ∧ Placed (r 11) s sig.length m := by
    obtain ⟨s, stored, text⟩ := site.sigAt.stored
    refine ⟨s, text, ?_⟩
    exact stored
  refine (redeemEnter site saved old u2 u8 u22 kept text place rfl).bind fun t now =>
    (redeemLoop cover site place rfl now).bind ?_
  rintro ⟨pc, w, out⟩ (failed | ⟨at_, w11, regs, saved, data, ptr, b, c, walk⟩)
  · exact redeemFail cover site hash failed
  dsimp only at at_ w11 regs saved walk
  subst at_
  have length := walk.length
  have count := walk.count
  rw [List.length_nil, Nat.add_zero] at length
  refine (redeemPlace cover site saved regs.u2 regs.u22 regs.kept (Nat.sub_le _ _) length
    walk.held).bind ?_
  rintro ⟨pc, w, mid⟩ ⟨at_, d, w15, place⟩
  dsimp only at at_ w15 place
  subst at_
  refine (redeemCopy site length w15 place).bind ?_
  rintro ⟨pc, w, fin⟩ ⟨at_, place, script⟩
  dsimp only at at_ place script
  subst at_
  refine (redeemCount cover site length place script).bind fun t now =>
    redeemEnd cover site (by omega) ?_ now
  rw [payToScriptHashSigOpCount, ite_eq_left hash, count, pushOnlyLastData]

end BtcLean.Impl.ISA.RV64.Chain
