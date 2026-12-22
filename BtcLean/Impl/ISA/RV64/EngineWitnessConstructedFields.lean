import BtcLean.Impl.ISA.RV64.EngineWitnessConstructedFrame

/-!
  # The actual RV64 verifier's fields

  Checked claims:
  * A successful parse publishes the full signature, the prefix,
    the key, the concrete script and the selected hash type.
  * The script address gives the original 25 locking bytes.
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

/-- The two signatures share a pointer and capacity. The prefix loses
one byte. The other fields are the original engine, key, script and method. -/
def VerifierFields (t : State) (heap : Memory) (k : UInt8) : Prop :=
  readLE heap (checkSigSP + 16) 8 = t.regs 16 ∧
  SliceAt heap (checkSigSP + 24) (t.regs 13) (t.regs 14) (t.regs 15) ∧
  SliceAt heap (checkSigSP + 48) (t.regs 13) (t.regs 14 + -1) (t.regs 15) ∧
  SliceAt heap (checkSigSP + 72) (t.regs 10) (t.regs 11) (t.regs 12) ∧
  SliceAt heap (checkSigSP + 96) 0x9000 25 25 ∧
  (readLE heap (checkSigSP + 120) 4).truncate 32 = k.toBitVec.zeroExtend 32

/-- Nil at the opcode is equivalent to both selected arguments
parsing successfully. This is independent of the method's value. -/
theorem Constructed.acceptedWith {bits : Word}
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key bits) :
    d.regs 10 = 0 ↔
      keyParses key.data = true ∧ signatureParses signature.data.dropLast = true := by
  rw [built.2.2.2.2.2.1]
  exact back.acceptedWith run

/-- A clear-flag call returns nil exactly on joint success. -/
theorem Constructed.accepted (built : Constructed b d) (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key) :
    d.regs 10 = 0 ↔
      keyParses key.data = true ∧ signatureParses signature.data.dropLast = true :=
  built.acceptedWith back run

/-- The actual successful return places all measured arguments and
the independent hash type into the opcode's record. -/
theorem Constructed.fieldsWith {bits : Word}
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key bits)
    (ok : d.regs 10 = 0) : VerifierFields t d.mem method := by
  have passed := (built.acceptedWith back run).mp ok
  have nil := run.acceptedWith.mpr passed
  have value := run.regs.2.2.2.2.1
  rw [passed.1, passed.2, ite_eq_left (by decide)] at value
  have words := back.2.2.2.2.2.1
  rw [decide_eq_true nil, value] at words
  obtain ⟨vm, p, n, cap, q, short, lim, ptr, len, room, script, size, space, k⟩ := words
  obtain ⟨slot, last⟩ := (built.filled ok).2
  rw [k] at last
  exact ⟨(slot 0 (by decide)).trans vm,
    ⟨(slot 1 (by decide)).trans p,
      (slot 2 (by decide)).trans n, (slot 3 (by decide)).trans cap⟩,
    ⟨(slot 4 (by decide)).trans q,
      (slot 5 (by decide)).trans short, (slot 6 (by decide)).trans lim⟩,
    ⟨(slot 7 (by decide)).trans ptr,
      (slot 8 (by decide)).trans len, (slot 9 (by decide)).trans room⟩,
    ⟨(slot 10 (by decide)).trans script, (slot 11 (by decide)).trans size,
      (slot 12 (by decide)).trans space⟩,
    last.trans (BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64))⟩

/-- The clear-flag result identifies the same slices and hash type. -/
theorem Constructed.fields (built : Constructed b d) (back : VerifierRecord t w y b)
    (run : ParseReturned t u w method signature key)
    (ok : d.regs 10 = 0) : VerifierFields t d.mem method :=
  built.fieldsWith back run ok

/-- Every byte addressed by the published script header belongs to
the selected locking program. -/
theorem Constructed.program (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) (size : h.length = 20)
    (ok : d.regs 10 = 0) :
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      d.mem (readLE d.mem (checkSigSP + 96) 8 + word j) =
        (Script.payToPubKeyHashScript h)[j].toBitVec := by
  have ptr := (built.fields back run ok).2.2.2.2.1.1
  have zero : ∀ x : Word, x + 0 = x := fun x => BitVec.add_zero x
  rw [zero] at ptr
  have keep := entry.path.kept.trans (built.kept back choice run)
  intro j hj
  rw [ptr]
  exact (keep.byte (high (by decide) (by decide : (0x9000 : Word).toNat + 25 ≤ 0x4000000))
    (separate (by decide) (by decide) (by decide))
    (show j < 25 by rwa [← keyHashLength size])).trans
      (entry.receiver.context.locking j hj)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
