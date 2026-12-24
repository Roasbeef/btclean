import BtcLean.Impl.ISA.X86.WitnessHashFields

/-!
  # The script in the x86-64 BIP143 preimage

  The script object holds up to 28 bytes inline. A longer script has a
  pointer in its first word and a size biased by 29. SignatureHash
  passes the length to the CompactSize writer and then the bytes to
  Write, unless the script is empty.

  Checked claims:
  * Both forms pass the exact script length.
  * Both forms pass the address of the first script byte.
  * An empty script skips the second call.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State}

/-- The CompactSize writer is linked below SignatureHash. -/
private theorem countUser : coreAMD64WriteCompactSizeBase.toNat < 2 ^ 47 := by decide

local notation "low32 " x:max => BitVec.zeroExtend 64 (BitVec.truncate 32 x)

/-- Counts below 2^32 survive a 32-bit register write. -/
private theorem low32_word {n : Nat} (fit : n < 2 ^ 32) : low32 (word n) = word n := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.truncate_eq_setWidth, 
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- Subtracting the external bias recovers the script length. -/
private theorem unbias {n : Nat} (fit : n < 2 ^ 31) :
    low32 (word (n + 29) + -29) = word n := by
  have : word (n + 29) + -29 = word n := by
    rw [show word (n + 29) = word n + 29 from BitVec.ofNat_add .., BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [this, low32_word (by omega)]

/-- The unsigned test against 28 separates the two script forms. -/
private theorem atMost {n : Nat} (fit : n < 2 ^ 32) :
    (decide ((word n).toNat < (28 : Word).toNat) || word n == (28 : Word)) = decide (n ≤ 28) := by
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eq : (word n == (28 : Word)) = decide (n = 28) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, size]
    rfl
  rw [size, eq, show (28 : Word).toNat = 28 from rfl]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- The zero test on a length register holds only for an empty script. -/
private theorem isZero {n : Nat} (fit : n < 2 ^ 32) :
    (word n == (0 : Word)) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-- The external size equals the bias only for an empty script. -/
private theorem isBias {n : Nat} (fit : n + 29 < 2 ^ 32) :
    (low32 (word (n + 29)) == low32 (29 : Word)) = decide (n = 0) := by
  rw [low32_word fit, show low32 (29 : Word) = 29 by decide]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  change n + 29 = 29 ↔ n = 0
  omega

/-- SUB recovers the length in the external form. -/
private theorem subBias {n : Nat} (fit : n < 2 ^ 31) :
    low32 (word (n + 29) - 29) = word n := by
  rw [BitVec.sub_eq_add_neg]
  exact unbias fit

/-- The biased size selects the script length for the count. -/
theorem countSite {script : Word} {n : Nat} (h : Point sp fs m rs g 1661#64 t)
    (env : Env p sp t.mem) (ctx : g 5 = sp + ctxAt) (body : g 3 = script)
    (size : readLE t.mem (script + 28#64) 4 = word n ∧ n ≤ 28 ∨
      readLE t.mem (script + 28#64) 4 = word (n + 29)) (small : n < 2 ^ 31)
    (read : UserSpan p.readable (script + 28#64) 4) :
    CheckedArrives p t (fun u =>
      Call .count sp fs g t.mem (sp + ctxAt) 1683#64 u ∧ u.regs 6 = word n) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k3 : r 3 = g 3 := k3
  have r3 : r 3 = script := k3.trans body
  x86_block code
  replace size : readLE mem (script + 28) 4 = word n ∧ n ≤ 28 ∨
    readLE mem (script + 28) 4 = word (n + 29) := size
  simp only [top, r3, zeroAdd]
  have c28 : low32 (28 : Word) = 28 := by decide
  refine ⟨read, env.push, ?_⟩
  rcases size with ⟨size, inline⟩ | size
  · have fit : n < 2 ^ 32 := by omega
    simp only [size, low32_word fit, c28, atMost fit, decide_eq_true inline, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨countUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
      saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl⟩
  · have fit : n + 29 < 2 ^ 32 := by omega
    simp only [size, low32_word fit, c28, atMost fit,
      decide_eq_false (show ¬n + 29 ≤ 28 by omega), Bool.not_false, ↓reduceIte,
      unbias small, low32_word (show n < 2 ^ 32 by omega)]
    exact ⟨countUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
      saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl⟩

/-- A nonempty script is passed from its first byte in either form. -/
theorem scriptSite {script data : Word} {n : Nat} (h : Point sp fs m rs g 1683#64 t)
    (env : Env p sp t.mem) (ctx : g 5 = sp + ctxAt) (body : g 3 = script)
    (form : readLE t.mem (script + 28#64) 4 = word n ∧ n ≤ 28 ∧ script = data ∨
      readLE t.mem (script + 28#64) 4 = word (n + 29) ∧ readLE t.mem script 8 = data)
    (small : n < 2 ^ 31) (some : 0 < n) (read : UserSpan p.readable script 32) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g t.mem (sp + ctxAt) 1713#64 u ∧ u.regs 6 = data ∧ u.regs 2 = word n) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k3 : r 3 = g 3 := k3
  have r3 : r 3 = script := k3.trans body
  have c28 : low32 (28 : Word) = 28 := by decide
  replace form : readLE mem (script + 28) 4 = word n ∧ n ≤ 28 ∧ script = data ∨
    readLE mem (script + 28) 4 = word (n + 29) ∧ readLE mem script 8 = data := form
  have field : UserSpan p.readable (script + 28) 4 := read.field 28 4 (by decide)
  have first : UserSpan p.readable script 8 := by simpa using read.field 0 8 (by decide)
  x86_block code
  simp only [r3, zeroAdd]
  refine ⟨field, ?_⟩
  rcases form with ⟨size, inline, eq⟩ | ⟨size, ptr⟩
  · subst eq
    have fit : n < 2 ^ 32 := by omega
    simp only [size, low32_word fit, c28, atMost fit, decide_eq_true inline, ↓reduceIte]
    x86_block code
    simp only [low32_word fit, isZero fit, decide_eq_false (show ¬n = 0 by omega), r3]
    simp only [Bool.not_false, ↓reduceIte]
    x86_block code
    simp only [top, low32_word fit]
    exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
      saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩
  · have fit : n + 29 < 2 ^ 32 := by omega
    simp only [size, low32_word fit, c28, atMost fit, Bool.false_eq_true,
      decide_eq_false (show ¬n + 29 ≤ 28 by omega), ↓reduceIte]
    x86_block code
    simp only [isBias fit, subBias small, decide_eq_false (show ¬n = 0 by omega),
      Bool.false_eq_true, ↓reduceIte]
    x86_block code
    simp only [top, r3, ptr, zeroAdd, addZero, low32_word (show n < 2 ^ 32 by omega)]
    exact ⟨first, env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
      saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, rfl, rfl⟩

/-- An empty script leaves the hash context alone and continues at the
amount. -/
theorem emptySite {script : Word} (h : Point sp fs m rs g 1683#64 t)
    (env : Env p sp t.mem) (body : g 3 = script)
    (form : readLE t.mem (script + 28#64) 4 = 0 ∨ readLE t.mem (script + 28#64) 4 = 29)
    (read : UserSpan p.readable (script + 28#64) 4) :
    CheckedArrives p t (fun u => Point sp fs m rs g 1713#64 u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, change⟩ := h
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace k3 : r 3 = g 3 := k3
  have r3 : r 3 = script := k3.trans body
  replace form : readLE mem (script + 28) 4 = 0 ∨ readLE mem (script + 28) 4 = 29 := form
  have user : (here + 1713#64).toNat < 2 ^ 47 := by decide
  x86_block code
  simp only [r3, zeroAdd]
  refine ⟨read, ?_⟩
  rcases form with size | size
  · simp (config := { decide := true }) only [size, ↓reduceIte]
    x86_block code
    x86_block code
    exact ⟨user, _, .refl, ⟨rfl, top, saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩, rfl, df,
      change⟩, rfl⟩
  · simp (config := { decide := true }) only [size, ↓reduceIte]
    x86_block code
    exact ⟨user, _, .refl, ⟨rfl, top, saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩, rfl, df,
      change⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
