import SailTrace
import BtcLean.Impl.ISA.RV64.SigOps

/-!
  # Core's RV64 signature operation counter in lockstep with Sail

  The linked GetScriptOp ends exactly where GetSigOpCount starts.
  The two adjacent images form a single, nonwrapping executable
  interval. Restrict execution to this interval before using the
  existing checked result for the counter.

  Checked claims:
  * Sail agrees on every locally decodable halfword across the
    complete pair of images.
  * For both accuracy flags the verified counter returns the Lean
    count through paired instructions, including every reader call.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count
open BtcLean.Script

set_option maxRecDepth 32768

/-- The two adjacent, file-backed symbols in their linked order. -/
def counterImage := coreRV64GetOp ++ coreRV64SigOps

private theorem counter_fetches : everyHalfword counterImage 0 387 = true := by
  rw [everyHalfword, counterImage, Array.toList_append]
  decide +kernel

variable {p : Permissions} {base head : Word} {m : Memory} {left right : Array (BitVec 8)}

private theorem joined (adjacent : head + BitVec.ofNat 64 left.size = base)
    (first : Text.Mapped head left m) (second : Text.Mapped base right m) :
    Text.Mapped head (left ++ right) m := by
  intro i hi
  rw [getElem!_pos (left ++ right) i hi]
  rw [Array.size_append] at hi
  by_cases h : i < left.size
  · rw [Array.getElem_append_left h, first i h, getElem!_pos left i h]
  have ok : i - left.size < right.size := by omega
  rw [Array.getElem_append_right (by omega), ← getElem!_pos right (i - left.size) ok, ← second _ ok, ← adjacent,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]

private theorem combined (adjacent : head.toNat + left.size = base.toNat)
    (first : TextAccess p head left.size) (second : TextAccess p base right.size) :
    TextAccess p head (left ++ right).size := by
  rw [Array.size_append]
  refine ⟨first.1, by have := second.2.1; omega, ?_⟩
  intro i hi
  by_cases h : i < left.size
  · exact first.2.2 i h
  have atNext : head + BitVec.ofNat 64 left.size = base := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have ok := second.2.2 (i - left.size) (by omega)
  rwa [← atNext, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)] at ok

private theorem narrowed {sp guard obj : Word}
    (access : SigOps.Access p base sp guard obj)
    (ex : TextAccess p (SigOps.target base) counterImage.size) :
    SigOps.Access (withinText p (SigOps.target base) counterImage.size) base sp guard obj := by
  have allBytes := (restricted ex).2
  refine ⟨⟨access.text.1, ?_⟩, ⟨access.reader.1, ?_⟩, access.cell, access.key,
    access.pointer, access.tag, access.aligned, access.read, access.write, access.below,
    access.save⟩
  · have tail := allBytes.field 548 coreRV64SigOps.size (by decide +kernel)
    have addr : SigOps.target base + BitVec.ofNat 64 548 = base := by
      rw [SigOps.target, BitVec.add_assoc]
      exact BitVec.add_zero base
    rw [addr] at tail
    exact tail
  · simpa using allBytes.field 0 coreRV64GetOp.size (by decide +kernel)

/-- On ordinary user RAM with the adjacent symbols loaded without
address wrap, the linked counter and all nested token reader calls
retire in Sail with equal states through the exact count return. -/
theorem paired_getSigOpCount (bias : Word) (r : Nat → Word) (m : Memory)
    (data stop guard : Word) (bytes : List UInt8) (accurate : Bool)
    (ramOK : UserRAM p) (room : 548 ≤ (bias + coreRV64SigOpsBase).toNat)
    (ctx : SigOps.Input (bias + coreRV64SigOpsBase) (r 2 + (-128)) guard r m data stop bytes)
    (got : External (r 2 + (-128)) 112 128 (SigOps.slot (bias + coreRV64SigOpsBase)) 8)
    (addr : readLE m (SigOps.slot (bias + coreRV64SigOpsBase)) 8 = guard)
    (even : (bias + coreRV64SigOpsBase + 104) &&& ~~~1 = bias + coreRV64SigOpsBase + 104)
    (link : r 1 &&& ~~~1 = r 1) (flag : r 11 = if accurate then 1 else 0)
    (fits : 20 * bytes.length < 2 ^ 31)
    (access : SigOps.Access p (bias + coreRV64SigOpsBase) (r 2 + (-128)) guard (r 10))
    (read : Span p.readable data bytes.length) :
    PairedReturn p (SigOps.target (bias + coreRV64SigOpsBase)) counterImage
      ⟨bias + coreRV64SigOpsBase, r, m⟩
        (SigOps.Returned r m (word (sigOpCount accurate bytes))) := by
  let pc := bias + coreRV64SigOpsBase
  have adjacent : SigOps.target pc + BitVec.ofNat 64 coreRV64GetOp.size = pc := by
    rw [SigOps.target, BitVec.add_assoc]
    exact BitVec.add_zero pc
  have pos : (SigOps.target pc).toNat + coreRV64GetOp.size = pc.toNat := by
    change 548 ≤ pc.toNat at room
    rw [SigOps.target, BitVec.toNat_add, show (-548 : Word).toNat = 2^64 - 548 by decide,
      show coreRV64GetOp.size = 548 by decide +kernel]
    omega
  have ex : TextAccess p (SigOps.target pc) counterImage.size :=
    combined (right := coreRV64SigOps) pos access.reader access.text
  exact paired_return counter_fetches ramOK ex (joined adjacent ctx.callee ctx.counter)
    (SigOps.checked_getSigOpCount bias r m data stop guard bytes accurate ctx got addr even
      link flag fits (narrowed access ex) read)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_getSigOpCount

end BtcLean.Impl.ISA.RV64.SailCheck
