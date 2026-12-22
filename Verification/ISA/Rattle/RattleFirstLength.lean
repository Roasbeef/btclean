import RattleSignatureReceiver

/-!
  # Proving the indexed second-length access is in range

  The machine reads the first integer's length at byte three. The
  next two signed comparisons bound both offsets used by the following
  code. Success supplies the exact permission for the indexed read.

  Checked claims:
  * The first length guards reach two distinct error paths or offset 137.
  * Success places the next read inside the supplied slice.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The first integer length recorded in the byte at offset three. -/
def firstLength (m : Memory) (r : Nat → Word) : Nat := (m (r 3 + 3)).toNat

/-- The first length fits in one unsigned byte. -/
theorem firstLength_lt (m : Memory) (r : Nat → Word) : firstLength m r < 256 :=
  (m (r 3 + 3)).isLt

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The word obtained by zero-extension represents the natural byte value. -/
theorem byte_word (x : Byte) : x.zeroExtend 64 = word x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.zeroExtend]

/-- A second write to a register replaces its first value. -/
theorem overwrite_gpr (r : Nat → Word) (i : Nat) (a b : Word) :
    put (put r i a) i b = put r i b := by
  funext j
  simp only [put_apply]
  split <;> rfl

/-- The exact register and branch results distinguish the two failed
length checks and the successful continuation. -/
def FirstResult (n : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  let a := firstLength m r
  k = (if n ≤ a + 4 then 4 else 8) ∧
  t.pc = btcdAMD64CheckSignatureEncodingBase +
    (if n ≤ a + 4 then 995 else if n ≤ a + 5 then 932 else 137) ∧
  t.regs = put (put r 6 (word a)) 8 (word a + if n ≤ a + 4 then 4 else 5) ∧
  t.fsBase = fs ∧ t.mem = m

/-- The linked code checks the two signed offsets against the represented
input length after reading just the byte at offset three. -/
theorem signature_first_length {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (read : UserSpan p.readable (r 3 + 3) 1) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 105, r, f, m, fs⟩ (FirstResult n r m fs) := by
  rattle_block mapped
  simp only [zeroAdd, readByte, byte_word]
  refine ⟨read, ?_⟩
  have bounded := firstLength_lt m r
  have le (i : Nat) (max : i ≤ 5) :
      (r 1).toInt ≤ (word (firstLength m r) + word i).toInt ↔ n ≤ firstLength m r + i := by
    rw [size, word_signed small]
    have add : word (firstLength m r) + word i = word (firstLength m r + i) :=
      (BitVec.ofNat_add _ _).symm
    rw [add]
    rw [word_signed (by omega)]
    omega
  by_cases noTag : n ≤ firstLength m r + 4
  · erw [ite_eq_left (decide_eq_true ((le 4 (by decide)).mpr noTag))]
    simp only [FirstResult, ite_eq_left noTag]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by rw [decide_eq_true_eq]; exact ((le 4 (by decide)).not.mpr noTag))]
  rattle_block mapped
  simp only [zeroAdd, overwrite_gpr]
  simp only [FirstResult, ite_eq_right noTag]
  by_cases noLen : n ≤ firstLength m r + 5
  · erw [ite_eq_left (decide_eq_true ((le 5 (by decide)).mpr noLen)), ite_eq_left noLen]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by rw [decide_eq_true_eq]; exact ((le 5 (by decide)).not.mpr noLen)),
    ite_eq_right noLen]
  exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reaching the second length load puts its dynamic offset strictly
inside the same permitted slice. -/
theorem FirstResult.second_read {n k : Nat} {t : State}
    (h : FirstResult n r m fs k t)
    (next : t.pc = btcdAMD64CheckSignatureEncodingBase + 137)
    (span : UserSpan p.readable (r 3) n) :
    firstLength m r + 5 < n ∧
      UserSpan p.readable (r 3 + word (firstLength m r + 5)) 1 := by
  obtain ⟨_, pc, _⟩ := h
  rw [next] at pc
  have inside : firstLength m r + 5 < n := by
    split at pc
    · exact absurd pc (by decide)
    split at pc
    · exact absurd pc (by decide)
    omega
  exact ⟨inside, span.field _ 1 inside⟩

#assert_axioms signature_first_length
#assert_axioms FirstResult.second_read

end BtcLean.Impl.ISA.X86.Rattle
