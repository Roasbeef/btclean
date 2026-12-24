import BtcLean.Impl.ISA.RV64.WitnessHashFields

/-!
  # The script in the RV64 BIP143 preimage

  The script object holds up to 28 bytes inline. A longer script has a
  pointer in its first word and a size biased by 29. SignatureHash
  passes the length to the CompactSize writer and then the bytes to
  Write, unless the script is empty.

  Checked claims:
  * Both forms pass the exact script length.
  * Both forms pass the address of the first script byte.
  * An empty script skips the second call.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State}

private theorem below31 {n : Nat} (fit : n < 2 ^ 31) : (word n).ult 2147483648#64 = true := by
  simp only [BitVec.ult, word, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

/-- A length below 2^31 survives the sign extension. -/
theorem signed_word {n : Nat} (fit : n < 2 ^ 31) : signed (word n) = word n := by
  have := below31 fit
  unfold signed
  generalize word n = y at this
  bv_decide

/-- The two shifts keep a length below 2^31. -/
private theorem shifts {n : Nat} (fit : n < 2 ^ 31) : word n <<< 32 >>> 32 = word n := by
  have := below31 fit
  generalize word n = y at this
  bv_decide

/-- Subtracting the external bias recovers the script length. -/
theorem unbias {n : Nat} (fit : n < 2 ^ 31) :
    signed (signed (word (n + 29)) + -29) = word n := by
  have := below31 fit
  rw [show word (n + 29) = word n + 29#64 from BitVec.ofNat_add ..]
  unfold signed
  generalize word n = y at this
  bv_decide

/-- An inline size passes the unsigned test against 28. -/
private theorem atMost {n : Nat} (fit : n ≤ 28) :
    decide ((word n).toNat ≤ BitVec.toNat (28 : Word)) = true := by
  rw [decide_eq_true_eq, word, BitVec.toNat_ofNat]
  exact (Nat.mod_le _ _).trans fit

/-- A biased size fails the unsigned test against 28. -/
theorem biased {n : Nat} (fit : n < 2 ^ 31) :
    decide ((signed (word (n + 29))).toNat ≤ BitVec.toNat (28 : Word)) = false := by
  have := below31 fit
  rw [show word (n + 29) = word n + 29#64 from BitVec.ofNat_add ..]
  change (signed (word n + 29#64)).ule 28#64 = false
  unfold signed
  generalize word n = y at this
  bv_decide

/-- The zero test on a length holds only for an empty script. -/
private theorem isZero {n : Nat} (fit : n < 2 ^ 31) :
    (word n == (0 : Word)) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-- The biased size selects the script length for the count. -/
theorem countSite {script : Word} {n : Nat} (h : Point sp m rs g 1518#64 t)
    (env : Env p sp t.mem) (ctx : g 18 = sp + ctxAt) (body : g 8 = script)
    (size : readLE t.mem (script + 28#64) 4 = word n ∧ n ≤ 28 ∨
      readLE t.mem (script + 28#64) 4 = word (n + 29)) (small : n < 2 ^ 31)
    (read : DataAccess p.readable (script + 28#64) 4) :
    CheckedArrives p t (fun u =>
      Call .count sp g t.mem (sp + ctxAt) 1542#64 u ∧ u.regs 11 = word n) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r8 : r 8 = script := (kept 8 (by decide)).trans body
  replace size : readLE mem (script + 28) 4 = word n ∧ n ≤ 28 ∨
    readLE mem (script + 28) 4 = word (n + 29) := size
  rv_window code ex
  simp only [r8, signed_eq]
  refine ⟨read, ?_⟩
  rcases size with ⟨size, inline⟩ | size
  · simp only [size, signed_word small, atMost inline, ↓reduceIte]
    rv_window code ex
    simp only [shifts small]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, r18, by rv_saved kept⟩, rfl⟩
  · simp only [size, biased small, Bool.false_eq_true, ↓reduceIte]
    rv_window code ex
    simp only [signed_eq, unbias small, shifts small]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, r18, by rv_saved kept⟩, rfl⟩

/-- A nonempty script is passed from its first byte in either form. -/
theorem scriptSite {script data : Word} {n : Nat} (h : Point sp m rs g 1542#64 t)
    (env : Env p sp t.mem) (ctx : g 18 = sp + ctxAt) (body : g 8 = script)
    (form : readLE t.mem (script + 28#64) 4 = word n ∧ n ≤ 28 ∧ script = data ∨
      readLE t.mem (script + 28#64) 4 = word (n + 29) ∧ readLE t.mem script 8 = data)
    (small : n < 2 ^ 31) (some : 0 < n) (read : DataAccess p.readable (script + 28#64) 4)
    (first : DataAccess p.readable script 8) :
    CheckedArrives p t (fun u => Call .write sp g t.mem (sp + ctxAt) 1566#64 u ∧
      u.regs 11 = data ∧ u.regs 12 = word n) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = sp + ctxAt := (kept 18 (by decide)).trans ctx
  have r8 : r 8 = script := (kept 8 (by decide)).trans body
  replace form : readLE mem (script + 28) 4 = word n ∧ n ≤ 28 ∧ script = data ∨
    readLE mem (script + 28) 4 = word (n + 29) ∧ readLE mem script 8 = data := form
  have more : decide (n = 0) = false := decide_eq_false (by omega)
  rv_window code ex
  simp only [r8, signed_eq]
  refine ⟨read, ?_⟩
  rcases form with ⟨size, inline, eq⟩ | ⟨size, ptr⟩
  · subst eq
    simp only [size, signed_word small, atMost inline, ↓reduceIte]
    rv_window code ex
    simp only [bne, isZero small, more, Bool.not_false, ↓reduceIte]
    rv_window code ex
    simp only [shifts small]
    exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, r8, rfl⟩
  · simp only [size, biased small, Bool.false_eq_true, ↓reduceIte]
    rv_window code ex
    simp only [signed_eq, unbias small, isZero small, more, Bool.false_eq_true, ↓reduceIte]
    rv_window code ex
    simp only [r8, ptr, shifts small]
    exact ⟨first, _, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, rfl, rfl⟩

/-- An empty script leaves the hash context alone and continues at the
amount. -/
theorem emptySite {script : Word} (h : Point sp m rs g 1542#64 t)
    (env : Env p sp t.mem) (body : g 8 = script)
    (form : readLE t.mem (script + 28#64) 4 = 0 ∨ readLE t.mem (script + 28#64) 4 = 29)
    (read : DataAccess p.readable (script + 28#64) 4) :
    CheckedArrives p t (fun u => Point sp m rs g 1566#64 u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r8 : r 8 = script := (kept 8 (by decide)).trans body
  replace form : readLE mem (script + 28) 4 = 0 ∨ readLE mem (script + 28) 4 = 29 := form
  rv_window code ex
  simp only [r8]
  refine ⟨read, ?_⟩
  rcases form with size | size
  · simp (config := { decide := true }) only [size, ↓reduceIte]
    rv_window code ex
    rv_window code ex
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩
  · simp (config := { decide := true }) only [size, ↓reduceIte]
    rv_window code ex
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
