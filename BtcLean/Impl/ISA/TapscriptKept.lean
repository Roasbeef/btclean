import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.SigOpsBudget
import BtcLean.Impl.ISA.TapscriptCheck

/-!
  # The inputs of a tapscript signature check in a later memory

  The signature opcodes first pop their operands and then check the signature.
  So the check starts in another memory than the opcode. The layout is the same
  on both architectures.

  Checked claims:
  * The inputs of the check stay valid if their bytes stay the same.
  * The charge for a signature changes only the budget.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {I J : Word → Prop}
  {P Q : Word → Prop} {m heap : Memory} {vm x sc : Word} {ctx : SpendContext} {most : Nat}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension} {key sig : List UInt8} {w : BitVec 32}

/-- The engine still executes the tapscript. -/
theorem Tapscript.kept (h : Tapscript P m vm x) (same : ∀ y, P y → heap y = m y)
    (sub : ∀ y, P y → Q y) : Tapscript Q heap vm x where
  program := h.program.mono sub
  version := by
    have low := h.program.field 0 8 (by decide)
    rw [show vm + 384 + word 0 = vm + 384 from BitVec.add_zero _] at low
    rw [read_kept same low]
    exact h.version
  witness := by
    have high := h.program.field 8 8 (by decide)
    rw [BitVec.add_assoc, show (384 : Word) + word 8 = 392 by decide] at high
    rw [read_kept same high]
    exact h.witness
  place := h.place.mono sub
  context := (read_kept same h.place).trans h.context
  some := h.some

/-- The policy flag stays the same. -/
theorem discourages_kept (span : Span P vm 4) (same : ∀ y, P y → heap y = m y) :
    discourages heap vm = discourages m vm := by
  unfold discourages
  rw [read_kept same span]

/-- The inputs of the check stay valid. -/
theorem TapscriptCheck.kept (h : TapscriptCheck p I m vm x ctx annex ext key sig most sc)
    (tx : TxRead.Spans (fun x => p.readable x ∧ I x) m (vm + 8)) (same : ∀ y, I y → heap y = m y)
    (sub : ∀ y, I y → J y) : TapscriptCheck p J heap vm x ctx annex ext key sig most sc := by
  have both : ∀ y, p.readable y ∧ I y → heap y = m y := fun y h => same y h.2
  have wide : ∀ y, p.readable y ∧ I y → p.readable y ∧ J y := fun y h => ⟨h.1, sub y h.2⟩
  have engine := h.engine.kept both
  exact {
    select := h.select.kept both wide
    engine := ⟨engine.1.mono wide, engine.2.1, engine.2.2.wider wide⟩
    flags := h.flags.mono wide
    short := h.short
    body := h.body.trans (tx.body both).symm
    long := h.long
    given := fun kind body found => by
      rw [h.engine.args both]
      exact (h.given kind body found).kept same sub }

/-- A budget that the opcode owns. -/
theorem Budget.of_owned (own : GoOwned p H a I (x + 60) 4 m)
    (value : readLE m (x + 60) 4 = w.zeroExtend 64) (sign : 0 ≤ w.toInt) :
    Budget p H a I m x w where
  read := own.read
  write := own.write
  off := own.off
  safe := own.safe
  apart := ⟨own.read.1, fun i lt mem => by
    have := own.apart _ mem
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
    omega⟩
  value := value
  sign := sign

/-- The charge for a signature changes only the budget. -/
theorem Budget.charges (h : Budget p H a I m x w) :
    GoEffect p C H a.sp [(x + 60, 4)] 0 m (Taproot.charged m x w sig) := by
  unfold Taproot.charged
  split
  · exact .refl
  exact h.effect m _

end BtcLean.Impl.ISA.Taproot
