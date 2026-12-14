import BtcLean.Impl.ISA.RV64.EngineResponderRegions

/-!
  # A concrete error copy for the RV64 entry witness

  The conversion contract covers every checked call to convT with
  readable data. Its stack pointer is not constrained by the contract.
  Choosing between two windows keeps the copy separate from any such
  caller. The concrete DropN path uses the first window.

  Checked claims:
  * The copy preserves each eight-byte field, including unaligned
    fields at any intermediate offset.
  * The same response function implements the runtime contract
    for every start state, preserving the earlier allocation windows.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps errorType)

set_option maxRecDepth 16384

/-- The runtime protects all bytes below a specified allocation window. -/
def prior (i : Nat) (x : Word) : Prop := x.toNat < (window i).toNat

/-- The first five windows and the stack remain protected throughout
the conversion. The chosen destination avoids the caller frame. -/
theorem copySpace (sp : Word) :
    Storage (prior 5) permissions.readable (destination sp) 24 ∧
    (destination sp).toNat % 8 = 0 ∧ DisjointRead sp 296 (destination sp) 24 := by
  have dest : (destination sp).toNat =
      if sp.toNat < 0x4048000 ∨ 0x4050018 ≤ sp.toNat then 0x4050000 else 0x4060000 := by
    unfold destination
    split <;> rfl
  have bounds : 0x4050000 ≤ (destination sp).toNat ∧
      (destination sp).toNat + 24 ≤ 0x4070000 := by rw [dest]; split <;> omega
  have fit : (destination sp).toNat + 24 ≤ 2 ^ 64 := by omega
  refine ⟨⟨?_, interval fit ?_, interval fit ?_⟩, ?_, ?_⟩
  · intro zero
    rw [zero] at bounds
    exact (by decide : ¬0x4050000 ≤ (0 : Word).toNat) bounds.1
  · intro x _ high
    change x.toNat < 0x4070000
    omega
  · intro x low _
    change ¬ x.toNat < 0x4050000
    omega
  · rw [dest]
    split <;> decide
  · intro j hj
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (destination sp).toNat + j < 2 ^ 64), dest]
    split <;> omega

/-- The chosen destination never overwrites a protected byte. -/
theorem copyKeeps (m : Memory) (src sp : Word) :
    Keeps (prior 5) m (copyError m src (destination sp)) := by
  intro x hx
  apply ite_eq_right
  intro hit
  have outside := (copySpace sp).1.2.2.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
  exact outside hx

/-- Copying from the pre-call memory preserves every word within
the 24-byte source, even if the source overlaps the destination. -/
theorem copyRead (m : Memory) (src dst off : Word) (n : Nat) (fit : off.toNat + n ≤ 24) :
    readLE (copyError m src dst) (dst + off) n = readLE m (src + off) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (by omega), BitVec.add_assoc dst, BitVec.add_assoc src,
      copyError, BitVec.add_comm dst, BitVec.add_sub_cancel]
    have lt : (off + BitVec.ofNat 64 n).toNat < 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ite_eq_left lt]

/-- At any permitted conversion the responder copies the actual
argument, restores the ABI and preserves all earlier windows. -/
theorem conversion (start : State) : Runtime permissions respond (prior 5) start := by
  intro s _ pc _ typ _
  let dst := destination (s.regs 2)
  have reply : respond s = some (resume s dst (copyError s.mem (s.regs 11) dst)) := by
    simp only [respond, pc, typ]
    rfl
  obtain ⟨space, aligned, sep⟩ := copySpace (s.regs 2)
  exact ⟨_, reply, ⟨rfl, rfl, rfl, copyKeeps _ _ _⟩,
    space, aligned, sep, fun off fit => copyRead _ _ _ off 8 fit⟩

end BtcLean.Impl.ISA.RV64.EngineWitness
