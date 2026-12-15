import BtcLean.Impl.ISA.RV64.EngineWitnessFindExit

/-!
  # Returning the selected script from RV64 findAndDelete

  Checked claims:
  * Both loop alternatives take the actual return with the selected
    header, precise output bytes and earlier caller words intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- The inner return selects the original array or the new output
buffer and preserves the original allocation capacity. -/
structure FindReturned (h bytes : List UInt8) (s t : State) : Prop where
  /-- The entire loop and the final checked return end in this state. -/
  trace : ∃ u, FindTrace s u ∧ Returns permissions u (· = t)
  /-- All writes lie in the scanner's three permitted regions. -/
  frame : FindFrame s.mem t.mem
  /-- The original program and pattern are still readable. -/
  view : FindView h bytes t.mem
  /-- Execution resumes at the original caller's length comparison. -/
  pc : t.pc = btcdRV64RemoveSignatureBase + 84
  /-- The caller's stack and goroutine have been restored. -/
  caller : t.regs 2 = patternEntrySP ∧ t.regs 27 = 0x6000
  /-- On a miss the pointer still refers to the original program. -/
  pointer : t.regs 10 = if bytes = h then deletionPtr else 0x9000
  /-- The length and capacity describe the selected slice. -/
  size : t.regs 11 = word (keyHashCode h bytes).length ∧ t.regs 12 = 25
  /-- Each byte of that slice agrees with the independent deletion. -/
  stored : ∀ i (hi : i < (keyHashCode h bytes).length),
    t.mem (t.regs 10 + word i) = (keyHashCode h bytes)[i].toBitVec

/-- The complete scanner including its linked RET yields precisely
the key-hash script with any matching signature push removed. -/
theorem FindAt.returned (state : FindAt h bytes 0 0 [] false s) :
    ∃ t, FindReturned h bytes s t := by
  obtain ⟨w, scan, frame, last⟩ := state.scan
  have zero : decide (bytes = h) = false →
      keyHashCode h bytes = Script.payToPubKeyHashScript h := by
    intro miss
    exact ite_eq_right (of_decide_eq_false miss)
  obtain ⟨u, finish, stores, result⟩ := last.exit zero
  have code := result.view.code 4 rfl
  obtain ⟨pre, t, path, decoded, ret, pc, same, top, thread, dst, len, cap⟩ :=
    findReturn (changed := decide (bytes = h)) code.1 code.2.1
      (readable (by decide)) (by decide) result.caller.1 result.view.slots.1
      result.pointer result.length result.capacity
  rw [← result.pc] at path
  refine ⟨t, ⟨u, scan.trans finish, pre, t, path, decoded, ret, rfl⟩,
    same.symm ▸ frame.trans stores, same.symm ▸ result.view, pc,
    ⟨top.trans (by decide), thread.trans result.caller.2⟩, ?_, ⟨len, cap⟩, ?_⟩
  · simpa only [decide_eq_true_eq] using dst
  rw [same, dst]
  exact result.stored

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
