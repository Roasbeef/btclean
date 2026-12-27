import BtcLean.Impl.ISA.X86.ModelEngine

/-!
  # The deeper stack of a P2SH spend in the concrete memory

  Checked claim: the example memory has the 392 bytes of stack that NewEngine needs
  below its frame when it looks for a witness program in the redeem script.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word DisjointRead readLE)
open BtcLean.Impl.ISA.X86.BuildWitness (lowest)
open BtcLean.Impl.ISA.X86.NewEngine

variable {body : TxBody} {i n : Nat} {input : TxIn} {sig pk : List UInt8} {flags : Script.Flags}
  {f : Flags}

/-- An object of the arena misses the stack below the frame. -/
theorem object_deep {ptr : Word} (low : ptr.toNat + n ≤ 0x500000000000) :
    DisjointRead (lowest old) 392 ptr n := by
  have : (lowest old).toNat = 0x5ffffffffe78 := by decide
  exact apart (by omega) (by omega) (.inr (by omega))

/-- The example memory has the deeper stack. -/
theorem redeem_stack (l : Fits body i input sig pk) :
    RedeemStack permissions live respond (start body i input sig pk) (registers flags i pk) f old
      0 where
  read := interval (by decide) fun x lo hi => by
    have : (lowest old).toNat = 0x5ffffffffe78 := by decide
    change _ ∧ 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
    omega
  write := interval (by decide) fun x lo hi => by
    have : (lowest old).toNat = 0x5ffffffffe78 := by decide
    change _ ∧ 0x4000000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
    omega
  free a n alive away := live_apart alive away (by decide) (by decide)
  objects vm pair t via := by
    obtain ⟨rfl, rfl, -⟩ := pair_place (start_used l) via
    exact ⟨object_deep (by decide), object_deep (by decide)⟩
  room := by
    change (readLE (start body i input sig pk) (thread + 16) 8).toNat < _
    rw [word_loaded l (v := 0) (field_mem (by simp [fields]))]
    decide

end BtcLean.Impl.ISA.X86.Model
