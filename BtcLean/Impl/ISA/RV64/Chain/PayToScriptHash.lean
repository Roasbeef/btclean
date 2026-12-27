import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.NarrowScript
import BtcLean.Impl.ISA.RV64.Chain.SigOps
import BtcLean.Impl.ISA.RV64.P2SH

/-!
  # The pay-to-script-hash test in Core's block validation on RV64

  `CScript::IsPayToScriptHash` has a proof on the first machine. Here it gets
  the form that the callers in block validation use. The script may be one that
  the program can write, as long as it lies outside the stack of the call.

  Checked claims:
  * `leads_isPayToScriptHash`: the function returns one exactly for the scripts
    of the specified template.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {bytes : List UInt8}

private theorem same_code : coreRV64IsPayToScriptHash = EvalImages.coreRV64IsPayToScriptHash := by
  delta coreRV64IsPayToScriptHash EvalImages.coreRV64IsPayToScriptHash
  exact Eq.refl _

/-- `CScript::IsPayToScriptHash` decides the template. -/
theorem leads_isPayToScriptHash (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32))
    (script : ScriptAt (p.only (r 2 - 32#64, 32)) (r 10) bytes m) :
    Leads p lib ⟨coreRV64IsPayToScriptHashBase, r, m⟩
      (Returned ⟨coreRV64IsPayToScriptHashBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = if isPayToScriptHash bytes then 1 else 0) := by
  refine leads_narrow (S := (r 2 - 32#64, 32)) host ?_
  replace host := Host.narrow (S := (r 2 - 32#64, 32)) host
  replace code := linked_narrow (S := (r 2 - 32#64, 32)) code
  replace stack := owned_narrow stack
  obtain ⟨object, small, data, stored, text⟩ := script
  have shown := object.shown
  have image := code .isPayToScriptHash
  simp only [CoreConnectRV64.image, same_code] at image
  have clear {a : Word} {n : Nat}
      (fix : Fixed (p.only (r 2 - 32#64, 32)).writable (a, n)) :
      DisjointRead (r 2 - 32#64) 32 a n := (apart_fixed fix stack.write .refl .refl).reads
  have view : Core.ScriptRange m data (data + word bytes.length) bytes := by
    refine ⟨?_, small, text.same⟩
    have := text.room
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have slot : coreRV64IsPayToScriptHashBase + 0x6b1602#64 = guardSlot := by decide
  have run := Verify.P2SH.returns_matches (p := p.only (r 2 - 32#64, 32)) (r := r) image.1
    (clear (fixed_text image.2)) stack.read stack.write stack.aligned (by bv_decide)
    (even_target _ link)
    (by rw [slot]; exact ⟨host.slot.aligned, host.slot.read⟩) (by rw [slot]; exact host.slotValue)
    ⟨host.guard.aligned, host.guard.read⟩ (clear host.guardFixed) (by region) (by region) stored
    view (clear object.fixed) (clear text.given.fixed) text.given.shown.read image.2
  refine (leads_returns run).mono fun t done => ?_
  obtain ⟨pc, ⟨_, h2, h3, h4, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, value,
    frame⟩ := done
  refine ⟨⟨pc, h2, fun j mem => ?_⟩, .framed frame (.head _), value⟩
  simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> assumption

end BtcLean.Impl.ISA.RV64.Chain
