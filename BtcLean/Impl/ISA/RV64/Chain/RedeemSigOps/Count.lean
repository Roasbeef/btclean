import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Short
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Place
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Site
import BtcLean.Impl.ISA.RV64.Chain.SeenSigOps
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
# The count of the redeem script

`CScript::GetSigOpCount(const CScript&)` calls the accurate count for the script
that it built and returns the block of that script.

Checked claims:

* `redeemCount`: afterwards the function has the count of the redeem script.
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

/-- The function has the count `n`. It still has its local vector. -/
def RedeemCounted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (spent n : Nat) (t : State) : Prop :=
  t.pc = coreRV64RedeemSigOpCountBase + 250#64 ∧ t.regs 2 = r 2 - 160#64 ∧
    t.regs 8 = sx (word n) ∧ t.regs 22 = cell ∧ Keeps [3, 4, 24, 25, 26, 27] t.regs r ∧
    RedeemSaved p lib cell r t.mem ∧ ∃ data b c, t.regs 9 = b ∧
      HeldVector p H (r 2 - 4368#64, 4368) (r 2 - 144#64) m spent data b c t.mem

set_option maxRecDepth 65536 in
/-- The count of the last push. -/
theorem redeemCount (cover : lib.Covers (heapLibrary H)) (site : RedeemSite p H r lock sig m)
    (short : data.length ≤ sig.length)
    (at_ : RedeemPlace p lib H cell r m spent data b c d u heap)
    (script : TempScript p H (r 2 - 120#64) data d heap) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 222#64, u, heap⟩
      (RedeemCounted p lib H cell r m spent (sigOpCount true data)) := by
  obtain ⟨u2, u8, u9, u10, u18, u19, u22, kept, saved, held, own, wrap, place⟩ := at_
  have taken := site.taken
  have stack := site.stack
  have small := site.small
  have limit : data.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le (short.trans small)
  have host := saved.host
  have callees := saved.callees
  have code' := saved.code .redeemSigOpCount
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have seen : SeenAt p (r 2 - 160#64 - 240#64, 240) (r 2 - 120#64) data heap := by
    refine script.seen (by region) (by omega) (by region) fun long => ?_
    rcases place with ⟨le, _⟩ | ⟨_, _, _, _, fresh, _⟩
    · omega
    · exact ((fresh.apart (a := r 2 - 4368#64) (n := 4368) taken).mono_right (by region)).symm
  rv_run code'
  rv_call (leads_countSeen (accurate := true) (bytes := data) host) with q out changes result
  rw [show r 2 - 160#64 - 240#64 = r 2 - 400#64 by rw [BitVec.sub_sub]; rfl] at changes
  have mine := held.since.owned (a := r 2 - 4368#64) (n := 4368) taken
  have part : Part (r 2 - 400#64, 240) (r 2 - 4368#64, 4368) := by region
  have still := changes_frozen (p := p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes (by simpa using taken_part mine part)
  have saved := saved.copied still (changes_copy changes (by simpa using by region))
  have held := held.after step still taken (by region) (by simp)
    (by simpa using .inl ⟨part, by region⟩)
  have object := changes_copy changes (a := r 2 - 120#64) (n := 32) (by simpa using by region)
  have size : readLE out (r 2 - 92#64) 4 =
      BitVec.ofNat 64 (if data.length ≤ 28 then data.length else data.length + 29) := by
    have := script.size
    rv_fact
  have codeAt := fun _ : Unit => saved.code
  replace object := fun _ : Unit => object
  clear changes script
  rcases place with ⟨le, rfl⟩ | ⟨long, valid, ptr, live, fresh, gap⟩
  · rw [ite_eq_left le] at size
    have code' := codeAt () .redeemSigOpCount
    rv_run code' 250
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd le no
    exact .done ⟨rfl, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved,
      _, _, _, by rv_fact, held⟩
  · rw [ite_eq_right (by omega)] at size
    have ptr : readLE out (r 2 - 120#64) 8 = d := by
      have := object ()
      rv_fact
    have live := step.blocks _ _ (by omega) valid live (by simp)
    have code' := codeAt () .redeemSigOpCount
    rv_run code' 250
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 250
    have host := saved.host
    rv_heap (leads_free (n := data.length) cover) with w fin same keeps _
    have release : H.Release [(r 2 - 160#64 - 4096#64, 4096)] out fin d data.length := by
      assumption
    rw [show r 2 - 160#64 - 4096#64 = r 2 - 4256#64 by rw [BitVec.sub_sub]; rfl] at release
    have mine := held.since.owned (a := r 2 - 4368#64) (n := 4368) taken
    have low : Part (r 2 - 4256#64, 4096) (r 2 - 4368#64, 4368) := by region
    have gone := Since.release release
    have offFrame : Apart (d, data.length) (r 2 - 88#64, 88) :=
      (fresh.apart (a := r 2 - 4368#64) (n := 4368) taken).mono_right (by region)
    have saved := saved.copied (by assumption) (keeps_copy gone.keeps
      (taken_part mine (by region)) (by simpa using ⟨offFrame, by region⟩))
    have held := held.after gone (by assumption) taken (by region)
      (by simpa using ⟨by omega, fresh, gap⟩) (by simpa using .inl ⟨low, by region⟩)
    exact .done ⟨rfl, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved,
      _, _, _, by rv_fact, held⟩

end BtcLean.Impl.ISA.RV64.Chain
