import BtcLean.Impl.ISA.X86.ExecuteEncodingReturn

/-!
  # The x86-64 flags in the signature and public-key checks

  Checked claims:
  * The two guards permit the same frame. Clearing the tested bits selects
    the nil-error epilogues without interpreting the payload bytes.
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

variable {site : Word} {code : Array (BitVec 8)} {off : Nat}

/-- The two exact linked methods that inspect encoding flags. -/
def EncodingSite (site : Word) (code : Array (BitVec 8)) (off : Nat) : Prop :=
  (site = btcdAMD64CheckSignatureEncodingBase ∧ code = btcdAMD64CheckSignatureEncoding ∧
    off = 1313) ∨ (site = btcdAMD64CheckPubKeyEncodingBase ∧
      code = btcdAMD64CheckPubKeyEncoding ∧ off = 252)

/-- The guards branch to different retry PCs and use the same frame. -/
theorem EncodingSite.enter (which : EncodingSite site code off)
    (mapped : Mapped site code m) (ex : UserSpan p.executable site code.size)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat) :
    CheckedArrives p ⟨site, r, f, m, fs⟩ (fun t =>
      t.pc = site + 10 ∧ t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  rcases which with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    x86_block mapped
    simp only [zeroAdd]
    refine ⟨guard, ?_⟩
    erw [ite_eq_right (above room)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- These are the bits actually tested before each nil return.
The signature check and key check have different return offsets. -/
def EncodingSkip (off : Nat) (bits : Word) : Prop :=
  bits.getLsbD 11 = false ∧
    (off = 1313 → bits.getLsbD 6 = false ∧ bits.getLsbD 7 = false) ∧
    (off = 252 → bits.getLsbD 15 = false)

/-- The signature check tests bits six, seven and eleven. The key check
tests fifteen and eleven. Both reach the same nil-error return code. -/
theorem EncodingSite.skip (which : EncodingSite site code off)
    (mapped : Mapped site code m) (ex : UserSpan p.executable site code.size)
    (skip : EncodingSkip off (r 2)) :
    CheckedArrives p ⟨site + 25, r, f, m, fs⟩ (fun t =>
      t.pc = site + word off ∧ t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  rcases which with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · x86_block mapped
    rw [ite_eq_right (by simpa using (skip.2.1 rfl).1)]
    x86_block mapped
    rw [ite_eq_right (by simpa using (skip.2.1 rfl).2)]
    x86_block mapped
    rw [ite_eq_left (by simpa using skip.1)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  · x86_block mapped
    rw [ite_eq_left (by simpa using skip.2.2 rfl)]
    x86_block mapped
    rw [ite_eq_left (by simpa using skip.1)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- An all-zero receiver word skips either encoding test. -/
theorem EncodingSite.clear (which : EncodingSite site code off)
    (mapped : Mapped site code m) (ex : UserSpan p.executable site code.size)
    (flags : r 2 = 0) :
    CheckedArrives p ⟨site + 25, r, f, m, fs⟩ (fun t =>
      t.pc = site + word off ∧ t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  apply which.skip mapped ex
  rw [flags]
  exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

end BtcLean.Impl.ISA.X86.Execute
