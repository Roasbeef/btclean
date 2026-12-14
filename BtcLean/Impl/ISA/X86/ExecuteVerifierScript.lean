import BtcLean.Impl.ISA.X86.ExecuteParseResult

/-!
  # The script selected by the x86-64 base verifier

  Checked claims:
  * The current index selects the second script, and the zero separator
    leaves all 25 bytes available to the verifier.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private def pick := isa_region btcdAMD64ParseBaseSigVerifier 159 42

/-- The selected locking script admits a suffix starting at separator zero. -/
theorem selectScript
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) (link : r 1 = vm) (idx : r 6 = 1)
    (engine : UserSpan p.readable vm 176) (pair : UserSpan p.readable main 48)
    (scripts : readLE m (vm + 128) 8 = main)
    (script : SliceAt m (main + 24) ptr 25 25) (sep : readLE m (vm + 168#64) 8 = 0) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 159, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 201 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = vm ∧ t.regs 2 = 25 ∧ t.regs 7 = 25 ∧
      t.regs 8 = 0 ∧ t.regs 9 = ptr) := by
  have picked := region_mapped code 159 42
  rw [← pick.property] at picked
  have fetch : UserSpan p.executable (btcdAMD64ParseBaseSigVerifierBase + 159)
      pick.val.size := ex.field 159 42 (by decide +kernel)
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at script
  x86_block picked
  simp only [zeroAdd, idx, link, scripts]
  have firstByte : readLE m (vm + 168) 8 = 0 := sep
  simp only [firstByte]
  rw [ite_eq_right (by exact fun bad => Nat.not_lt_zero _ (of_decide_eq_true bad))]
  exact ⟨engine.field 128 8 (by decide), pair.field 32 8 (by decide),
    engine.field 168 8 (by decide), pair.field 24 8 (by decide), pair.field 40 8 (by decide),
    by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, link, script.2.2, script.2.1, rfl, script.1⟩

end BtcLean.Impl.ISA.X86.Execute
