import BtcLean.Impl.ISA.RV64.VerifyVerdict

/-!
  # Witness policy after a true legacy stack item

  A short locking script fails the witness and P2SH template checks.
  A supplied witness can still force rejection. The verifier tests
  the begin and end of the witness vector only when the flag is set.

  Checked claims:
  * With both flags off the caller accepts without a template call.
  * With P2SH on the result depends on witness enforcement and emptiness.
  * A witness containing one empty item still has a nonempty vector.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard witness : Word} {enabled empty : Bool}

/-- Equality of the witness vector cursors represents emptiness.
Individual elements need no representation on this path. -/
def WitnessView (p : Permissions) (m : Memory) (witness : Word) (empty : Bool) : Prop :=
  Span p.readable witness 16 ∧ witness.toNat % 8 = 0 ∧
    (readLE m witness 8 == readLE m (witness + 8) 8) = empty

/-- The two pointers of a represented vector of 24-byte items agree
exactly when its list of witness elements is empty. -/
theorem witnessView {items : List (List UInt8)} {first : Word}
    (read : Span p.readable witness 16) (aligned : witness.toNat % 8 = 0)
    (start : readLE m witness 8 = first)
    (stop : readLE m (witness + 8) 8 = first + BitVec.ofNat 64 (24 * items.length))
    (fits : first.toNat + 24 * items.length < 2 ^ 64) :
    WitnessView p m witness items.isEmpty := by
  refine ⟨read, aligned, ?_⟩
  rw [start, stop, Bool.eq_iff_iff, beq_iff_eq, List.isEmpty_iff_length_eq_zero]
  have size : 24 * items.length < 2 ^ 64 := by omega
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt fits]
  omega

/-- Only the two vector cursors have to survive the intervening calls. -/
theorem WitnessView.after {a : Word} {n : Nat} (view : WitnessView p m witness empty)
    (frame : Scan.Framed m heap a n) (safe : DisjointRead a n witness 16) :
    WitnessView p heap witness empty := by
  have first : readLE heap witness 8 = readLE m witness 8 :=
    frame _ _ (by simpa using safe.field 0 8 (by decide))
  have last : readLE heap (witness + 8) 8 = readLE m (witness + 8) 8 :=
    frame _ _ (safe.field 8 8 (by decide))
  exact ⟨view.1, view.2.1, by rw [first, last, view.2.2]⟩

/-- The final decision preserves the caller information and changes no memory. -/
def Decision (base sp guard : Word) (r : Nat → Word) (m : Memory) (ok : Bool) (t : State) : Prop :=
  t.pc = (if ok then base + 988 else base + 918) ∧ t.mem = m ∧ Reporting r sp guard t.regs

/-- When the script matches neither template and witness checking
is enabled, the two cursors decide whether the witness is unexpected. -/
theorem inspectWitness (mapped : Text.Mapped base verdictCode m)
    (args : Reporting r sp guard regs) (ptr : regs 18 = witness)
    (view : WitnessView p m witness empty) (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 906, regs, m⟩ (Decision base sp guard r m empty) := by
  obtain ⟨read, align, cursors⟩ := view
  rv_block mapped
  rw [ptr, cursors]
  refine ⟨⟨align, by simpa using read.field 0 8 (by decide)⟩,
    Spend.rvSlot read align (by decide) (by decide) (by decide), _, .refl, ?_, rfl, ?_⟩
  · rfl
  · exact args

/-- With witness checking and P2SH disabled, the policy-only clean
stack test is off. The true result is final. -/
theorem plain (mapped : Text.Mapped base verdictCode m)
    (args : Reporting r sp guard regs) (off : regs 9 &&& 256 = 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 670, regs, m⟩ (Decision base sp guard r m true) := by
  rv_block mapped
  rw [off, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, args⟩

/-- After a false P2SH result Core reads the witness only if checking
is enabled. It accepts exactly when there is no unexpected witness. -/
theorem afterP2SH (mapped : Text.Mapped base verdictCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (args : Reporting r sp guard regs) (no : regs 10 = 0)
    (off : regs 9 &&& 256 = 0) (check : regs 25 = if enabled then 2048 else 0)
    (ptr : regs 18 = witness) (none : readLE m (sp + 16) 8 = 0)
    (view : enabled → WitnessView p m witness empty)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 888, regs, m⟩ (Decision base sp guard r m (!(enabled && !empty))) := by
  rv_block mapped
  rw [no, ite_eq_right (by decide)]
  rv_block mapped
  rw [off, ite_eq_right (by decide)]
  rv_block mapped
  cases enabled
  · rw [check, ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, rfl, args⟩
  rw [check, ite_eq_right (by decide)]
  rv_block mapped 906
  rw [args.1.1, none, ite_eq_right (by decide)]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  simp only [Bool.true_and, Bool.not_not]
  exact inspectWitness mapped args ptr (view rfl) ex

end BtcLean.Impl.ISA.RV64.Verify
