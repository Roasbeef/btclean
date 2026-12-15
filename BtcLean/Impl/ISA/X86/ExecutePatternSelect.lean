import BtcLean.Impl.ISA.X86.ExecutePatternSave

/-!
  # The three reachable pushEncoding branches

  Checked claims:
  * Every signature length up to 520 selects a one-, two- or
    three-byte header before allocating the pattern.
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

variable {s t u v : State}

/-- These are the three reached allocation sites, indexed by the
payload length used by the linked signed comparisons. -/
def patternSite (n : Nat) : Word :=
  if n ≤ 75 then 203 else if n ≤ 255 then 156 else 60

private theorem smallSigned {n : Nat} (bound : n ≤ 520) :
    (word n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- The three signed comparisons classify the original length, leaving
all register values, memory and FS unchanged at the selected site. -/
theorem patternSelect {n : Nat}
    (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding m)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (len : r 3 = word n) (bound : n ≤ 520) :
    CheckedArrives p ⟨btcdAMD64PushEncodingBase + 28, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushEncodingBase + patternSite n ∧ t.regs = r ∧
      t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  simp only [len, smallSigned bound]
  by_cases short : n ≤ 75
  · rw [ite_eq_left (by simp; omega), patternSite, ite_eq_left short]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simp; omega)]
  x86_block mapped
  simp only [len, smallSigned bound]
  by_cases medium : n ≤ 255
  · rw [ite_eq_left (by simp; omega), patternSite, ite_eq_right short, ite_eq_left medium]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simp; omega)]
  x86_block mapped
  simp only [len, smallSigned bound]
  rw [ite_eq_right (by simp; omega), patternSite, ite_eq_right short, ite_eq_right medium]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
