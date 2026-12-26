import BtcLean.Impl.ISA.RV64.OpTapscriptBuild

/-!
  # The verdict of a tapscript signature check in btcd on RV64

  The opcode moves the answer of the verify method to the common test of all
  signature checks. In tapscript a signature that is not empty must be valid,
  so the answer false is a script error there.

  Checked claims:
  * The answer of the verify method reaches the common test.
  * The answer false for a signature that is not empty is an error.
-/

namespace BtcLean.Impl.ISA.RV64.OpTapscript

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link x : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {q : Operands} {sig : List UInt8} {area : List (Nat × Nat)}

/-- The registers at the common test. The low byte of X10 is the answer. -/
def Tested (q : Operands) (sig : List UInt8) (bit : Bool) (r : Nat → Word) : Prop :=
  r 10 &&& 0xff = (if bit then 1 else 0) ∧ r 11 = word sig.length ∧ r 16 = q.vm

/-- The answer of the verify method reaches the common test. -/
theorem judge (code : Linked p I start opText)
    (h : ReadyIn 1104 area p H sp g depth I start first (checkSig + 2048) (kept q link sig) cost s)
    {bit : Bool} (at_ : s.regs 10 &&& 0xff = if bit then 1 else 0) :
    CheckedArrives p s fun u =>
      ReadyIn 1104 area p H sp g depth I start first (checkSig + 2054) (kept q link sig) cost u ∧
        Tested q sig bit u.regs := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have size : readLE s.mem (sp + 360) 8 = word sig.length :=
    h.locals.holds (360, 8, word sig.length) (by simp)
  have engine : readLE s.mem (sp + 1096) 8 = q.vm := h.locals.holds (1096, 8, q.vm) (by simp)
  rv_until text ex 2054
  simp only [h.stack, size, engine]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩, at_, rfl, rfl⟩

/-- In tapscript a wrong signature that is not empty is an error, which the
opcode builds in its frame. -/
theorem refuse (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 2054) (kept q link sig) cost s)
    (test : Tested q sig false s.regs)
    (engine : Tapscript (fun x => p.readable x ∧ I x) start q.vm x) (line : q.vm.toNat % 8 = 0)
    (short : sig.length < 2 ^ 64) (signed : sig ≠ []) :
    CheckedArrives p s (Raises 1104 opArea p H sp g depth I start first (kept q link sig) cost
      1024 (checkSig + 2138)) := by
  obtain ⟨bit, size, vm⟩ := test
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have context : readLE s.mem (q.vm + 424) 8 = x :=
    (seat.frame.read (engine.place.mono fun _ h => h.2)).trans engine.context
  have filled : word sig.length ≠ 0 := fun zero => signed ((empty_word short).mp zero)
  have lined : (q.vm + 424).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (q.vm.toNat + 424) % 2 ^ 64 % 8 = 0
    omega
  rw [ite_eq_right (by decide)] at bit
  rv_window text ex
  simp only [show s.regs 10 &&& 255 = 0 from bit]
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [vm, context]
  refine ⟨⟨lined, engine.place.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by simpa using engine.some)]
  rv_window text ex
  simp only [size]
  rw [ite_eq_left (by simpa using filled)]
  rv_error_step h seat text ex code 1024
  rv_error_step h seat text ex code 1032
  rv_error_step h seat text ex code 1040
  rv_window text ex
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by change _ + _ = _; decide, h.stack, h.thread, seat⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide, rfl⟩

/-- The error of a wrong signature leaves the opcode. -/
theorem leaveRefusal (code : Linked p I start opText)
    (h : InOp p H sp g depth I start first (checkSig + 2138) (kept q link sig) cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Fails 1056 sp g link t ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, back⟩ := h.linkGet (link := link) (by simp) (by decide)
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread, by change (_ + _ : Word) ≠ 0; decide⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.OpTapscript
