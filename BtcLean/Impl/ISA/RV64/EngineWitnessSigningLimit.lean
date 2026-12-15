import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHeader

/-!
  # The ordinary signing caller chooses its next loop

  Checked claims:
  * NONE writes a zero output length and reloads the input count.
  * In-range SINGLE stores index plus one and starts the blanking loop.
  * All remaining base types keep every output and reach the flag test.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script

variable {y z w x : State}

/-- The next PC and initial registers for each of the three ordinary
branches of the legacy signing method. -/
def ModePoint (body : TxBody) (i : Nat) (method : UInt8) (b : State) : Prop :=
  if Sighash.isNone method.toUInt32 then
    b.pc = btcdRV64CalcSignatureHashBase + 754 ∧
    b.regs 5 = word body.inputs.val.length ∧ b.regs 6 = 0
  else if Sighash.isSingle method.toUInt32 then
    b.pc = btcdRV64CalcSignatureHashBase + 614 ∧ b.regs 5 = 0 ∧ b.regs 6 = word (i + 1)
  else b.pc = btcdRV64CalcSignatureHashBase + 414

/-- On the nonexceptional path, SINGLE always passes the actual
unsigned comparison against the copied output capacity. -/
theorem signingRoom (single : Sighash.isSingle method.toUInt32)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (bound : body.outputs.val.length ≤ 2 ^ 17)
    (fields : SigningFields body m (signingSP + 72)) :
    (word i + 1).toNat ≤ (readLE m (signingSP + 120) 8).toNat := by
  have lt : i < body.outputs.val.length := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
  have cap : readLE m (signingSP + 120) 8 = word body.outputs.val.length := fields.room
  rw [cap, show word i + 1 = word (i + 1) from (BitVec.ofNat_add ..).symm]
  simp only [word, BitVec.toNat_ofNat]
  omega

/-- The reached mode compare and its checked successor establish
the correct output count and change no other memory. -/
theorem SigningCursor.adjust (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (loop : SigningCursor body i ptr code.length z body.inputs.val.length w)
    (test : x.pc = btcdRV64CalcSignatureHashBase + 360)
    (regs : x.regs = w.regs) (mem : x.mem = w.mem)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)) :
    ∃ b, CheckedTrace permissions x b ∧ ModePoint body i method b ∧
      (b.regs 2 = signingSP ∧ b.regs 27 = 0x6000) ∧ b.regs 9 = word i ∧
      Framed w.mem b.mem (signingSP + 112) 8 ∧ readLE b.mem (signingSP + 112) 8 =
        word (TxCopy.outputCount i body.outputs.val.length method.toUInt32) := by
  obtain ⟨a, path, pc, sp, idx, g, same⟩ := loop.choose entry copied test regs mem
  have img := entry.signing.after (copied.kept.kept.trans loop.frame.kept)
  have safe : DisjointRead signingSP 296 btcdRV64CalcSignatureHashBase
      btcdRV64CalcSignatureHash.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  unfold ModePoint TxCopy.outputCount
  by_cases none : Sighash.isNone method.toUInt32
  · rw [ite_eq_left none] at pc
    obtain ⟨b, step, dest, stack, count, cursor, index, thread, store⟩ :=
      signingNoOutputs img.1 img.2.1 safe (writable (by decide) (by decide))
        (readable (by decide)) (by decide) sp
    rw [← pc, ← same] at step
    refine ⟨b, path.trans step, ?_, ⟨stack, thread.trans g⟩, index.trans idx, ?_, ?_⟩
    · rw [ite_eq_left none]
      exact ⟨dest, count.trans loop.fields.count, cursor⟩
    · rw [store]
      exact fun _ _ gap => gap.read_store ..
    rw [store, Scan.read_eight, ite_eq_left none]
    rfl
  simp only [ite_eq_right none] at pc ⊢
  by_cases single : Sighash.isSingle method.toUInt32
  · rw [ite_eq_left single] at pc
    obtain ⟨b, step, dest, stack, cursor, count, index, thread, store⟩ :=
      signingOneOutput img.1 img.2.1 safe (writable (by decide) (by decide))
        (readable (by decide)) (by decide) sp
        (by rw [idx]; exact signingRoom single regular entry.tx.limits.outputs loop.fields)
    rw [← pc, ← same] at step
    have inc : a.regs 9 + 1 = word (i + 1) := by rw [idx, word, word, BitVec.ofNat_add]; rfl
    refine ⟨b, path.trans step, ?_, ⟨stack, thread.trans g⟩, index.trans idx, ?_, ?_⟩
    · rw [ite_eq_left single]
      exact ⟨dest, cursor, count.trans inc⟩
    · rw [store]
      exact fun _ _ gap => gap.read_store ..
    rw [store, Scan.read_eight, ite_eq_left single, inc]
  simp only [ite_eq_right single] at pc ⊢
  refine ⟨a, path, pc, ⟨sp, g⟩, idx, ?_, ?_⟩
  · rw [same]
    exact fun _ _ _ => rfl
  rw [same]
  exact loop.fields.length

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
