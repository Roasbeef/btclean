import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierBack

/-!
  # The constructed RV64 verifier as read by the opcode

  Checked claims:
  * Both caller links remain live after the linked constructor returns.
  * Failure clears every result word. Success publishes tag one and
    all fields of the selected verifier.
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

variable {y b d : State}

/-- The constructor leaves both saved links untouched even though
the caller's link lies between its locals and output. -/
theorem Constructed.links (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) :
    readLE d.mem verifierSP 8 = btcdRV64OpcodeCheckSigBase + 1728 ∧
    readLE d.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
  rw [built.2.2.1, verifierResult_link]
  refine ⟨(back.frame _ _ (separate (by decide) (by decide) (by decide))).trans
    choice.links.2.1, ?_⟩
  rw [verifierResult_framed _ _ _ (separate (by decide) (by decide) (by decide)),
    verifierLocal_framed _ _ _ (separate (by decide) (by decide) (by decide)),
    back.frame _ _ (separate (by decide) (by decide) (by decide))]
  exact choice.links.2.2

/-- If the opcode sees a non-nil error, the entire 288-byte returned
object consists of thirty-six zero doublewords. -/
theorem Constructed.empty (built : Constructed b d) (err : d.regs 10 ≠ 0)
    (j : Nat) (hj : j < 36) :
    readLE d.mem (checkSigSP + 8 + word (8 * j)) 8 = 0 := by
  rw [built.2.2.2.2.2.1] at err
  rw [built.2.2.1, verifierResult, ite_eq_right err]
  exact verifierBlank_word (verifierLocal b) (verifierSP + 296) j hj

/-- The first copy and the tag write preserve every local field. -/
theorem verifierTagged_slots (b : State) :
    VerifierSlots (verifierTagged b) (verifierSP + 64) b.regs := by
  have gap : DisjointRead (verifierSP + 64) 112 (verifierSP + 176) 112 :=
    separate (by decide) (by decide) (by decide)
  have slots : VerifierSlots (verifierLocal b) (verifierSP + 64) b.regs :=
    (saveVerifier_slots b.mem verifierSP b.regs).copied gap
  have apart : DisjointRead (verifierSP + 296) 288 (verifierSP + 64) 112 :=
    separate (by decide) (by decide) (by decide)
  constructor
  · intro j hj
    exact (verifierTagged_framed b _ _ (apart.field (8 * j) 8 (by omega))).trans (slots.1 j hj)
  rw [verifierTagged_framed b _ _ (apart.field 104 4 (by decide))]
  exact slots.2

/-- The nil return leaves tag one and the complete verifier record in
the caller's own slots. The padding above the method remains unrestricted. -/
theorem Constructed.filled (built : Constructed b d) (ok : d.regs 10 = 0) :
    readLE d.mem (checkSigSP + 8) 1 = 1 ∧ VerifierSlots d.mem (checkSigSP + 16) b.regs := by
  rw [built.2.2.2.2.2.1] at ok
  rw [built.2.2.1, verifierResult, ite_eq_left ok]
  constructor
  · rw [copyVerifier_framed _ _ _ 14 (by decide) _ _
      (separate (by decide) (by decide) (by decide))]
    rw [readByte, verifierTagged, show checkSigSP + 8 = verifierSP + 296 by decide]
    simp [storeLE]
  exact (verifierTagged_slots b).copied (dst := verifierSP + 304)
    (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
