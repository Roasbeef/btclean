import BtcLean.Impl.ISA.X86.EngineWitnessSigningResetReturn

/-!
  # The live writer lookup frame

  Checked claims:
  * Reset preserves the driver and signing links, the argument
    closure and all the installed hash methods and descriptors.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- After Reset the driver can reload the same record pointer and
still has the caller resources from the allocator continuation. -/
theorem ResetReturn.ready (result : ResetReturn y z) (state : HashState x y) :
    HashState x z ∧ readLE z.mem (driverSP + 96) 8 = hashPtr := by
  have after : HashFrame y.mem z.mem 120 := by
    rw [result.mem]
    exact HashFrame.reset fun _ _ _ _ => rfl
  have keep := after.kept (by decide)
  have saved : ∀ a : Word, (driverSP + 104).toNat ≤ a.toNat → a.toNat + 8 ≤ hashPtr.toNat →
      readLE z.mem a 8 = readLE y.mem a 8 := by
    intro a lo hi
    rw [result.mem, resetMemory_frame _ _ _ (separate (by decide) (by omega) (.inr hi))]
    have base : driverSP.toNat + 104 = (driverSP + 104).toNat := by decide
    exact resetStack_frame _ _ _ (separate (by decide) (by omega) (.inl (by omega)))
  obtain ⟨sp, bp, gor, fs, lo, hi⟩ := result.caller
  refine ⟨⟨by rw [result.mem]; exact state.frame.reset,
    SigningSerial.after state.linked keep, state.methods.after keep,
    (keep _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans state.guard,
    ⟨sp, bp, gor, fs.trans state.caller.2.2.2.1, lo, hi⟩,
    ⟨(saved _ (by decide) (by decide)).trans state.saved.1,
      (saved _ (by decide) (by decide)).trans state.saved.2⟩,
    (saved _ (by decide) (by decide)).trans state.arg⟩, ?_⟩
  rw [result.mem, resetMemory_frame _ _ _ (separate (by decide) (by decide) (by decide)),
    resetStack, DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact readLE_store64 ..

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
