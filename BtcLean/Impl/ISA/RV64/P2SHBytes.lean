import BtcLean.Impl.ISA.RV64.P2SHEntry

/-!
  # Core RV64 P2SH byte comparisons

  Both storage modes join at the push-length test. The helper
  needs only the first, second and last bytes of a candidate.

  Checked claims:
  * The inline and external cases compare byte zero with OP_HASH160.
  * A matching candidate must push 20 bytes and end in OP_EQUAL.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.P2SH

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- A caller-saved change to a0, a3 or a4 retains the live registers. -/
theorem Live.scratch {out : Nat → Word} (live : Live r regs sp guard)
    (keep : ∀ j, j ≠ 10 → j ≠ 13 → j ≠ 14 → out j = regs j) : Live r out sp guard := by
  obtain ⟨top, ptr, held⟩ := live
  refine ⟨(keep 2 (by decide) (by decide) (by decide)).trans top,
    (keep 15 (by decide) (by decide) (by decide)).trans ptr, ?_⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  exact keep j hj.2.1 hj.2.2.1 hj.2.2.2.1

/-- With an inline candidate, the linked first-byte test selects
the push-length check exactly for OP_HASH160. -/
theorem inlineFirst (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size)
    (live : Live r regs sp guard) (ptr : regs 10 = data) (read : DataAccess p.readable data 1) :
    CheckedArrives p ⟨base + 98, regs, m⟩ (fun t =>
      t.pc = (if readLE m data 1 = 169 then base + 72 else base + 32) ∧
      t.mem = m ∧ Live r t.regs sp guard ∧ t.regs 10 = data) := by
  rv_block mapped
  rw [ptr]
  refine ⟨read, ?_⟩
  rcases eq_or_ne (readLE m data 1) 169 with eq | ne
  case' inl =>
    rw [eq, ite_eq_right (by decide), ite_eq_left rfl]
    rv_block mapped
  case' inr => rw [ite_eq_left (by simpa using ne), ite_eq_right ne]
  all_goals
    refine ⟨_, .refl, rfl, rfl, live.scratch ?_, ptr⟩
    intro j a b c
    simp [put_apply, b, c]

/-- A 23-byte external script takes the same first-byte test after
loading its pointer from the prevector. -/
theorem externalFirst (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size)
    (live : Live r regs sp guard)
    (ptr : readLE m (regs 10) 8 = data) (access : DataAccess p.readable (regs 10) 8)
    (read : DataAccess p.readable data 1) :
    CheckedArrives p ⟨base + 58, regs, m⟩ (fun t =>
      t.pc = (if readLE m data 1 = 169 then base + 72 else base + 32) ∧
      t.mem = m ∧ Live r t.regs sp guard ∧ t.regs 10 = data) := by
  rv_block mapped
  rw [ptr]
  refine ⟨access, read, ?_⟩
  rcases eq_or_ne (readLE m data 1) 169 with eq | ne
  case' inl => rw [eq, ite_eq_right (by decide), ite_eq_left rfl]
  case' inr => rw [ite_eq_left (by simpa using ne), ite_eq_right ne]
  all_goals
    refine ⟨_, .refl, rfl, rfl, live.scratch ?_, rfl⟩
    intro j a b c
    simp [put_apply, a, b, c]

/-- The next comparison requires a direct push of twenty bytes. -/
theorem pushLength (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size)
    (live : Live r regs sp guard) (ptr : regs 10 = data)
    (read : DataAccess p.readable (data + 1) 1) :
    CheckedArrives p ⟨base + 72, regs, m⟩ (fun t =>
      t.pc = (if readLE m (data + 1) 1 = 20 then base + 82 else base + 32) ∧
      t.mem = m ∧ Live r t.regs sp guard ∧ t.regs 10 = data) := by
  rv_block mapped
  rw [ptr]
  refine ⟨read, ?_⟩
  rcases eq_or_ne (readLE m (data + 1) 1) 20 with eq | ne
  case' inl => rw [eq, ite_eq_right (by decide), ite_eq_left rfl]
  case' inr => rw [ite_eq_left (by simpa using ne), ite_eq_right ne]
  all_goals
    refine ⟨_, .refl, rfl, rfl, live.scratch ?_, ptr⟩
    intro j a b c
    simp [put_apply, b, c]

private theorem eq135 (x : Word) : (x + -135).toNat < (1 : Word).toNat ↔ x = 135 := by
  rw [← BitVec.sub_eq_add_neg]
  change (x - 135).toNat < 1 ↔ _
  rw [Nat.lt_one_iff, ← BitVec.toNat_inj, BitVec.toNat_sub]
  change (2^64 - 135 + x.toNat) % 2 ^ 64 = 0 ↔ x.toNat = 135
  omega

/-- The linked equality test returns one precisely for a final OP_EQUAL. -/
theorem checkLast (mapped : Text.Mapped base coreRV64IsPayToScriptHash m)
    (ex : TextAccess p base coreRV64IsPayToScriptHash.size)
    (live : Live r regs sp guard) (ptr : regs 10 = data)
    (read : DataAccess p.readable (data + 22) 1) :
    CheckedArrives p ⟨base + 82, regs, m⟩ (fun t =>
      t.pc = base + 34 ∧ t.mem = m ∧ Live r t.regs sp guard ∧
      t.regs 10 = (if readLE m (data + 22) 1 = 135 then 1 else 0)) := by
  subst data
  rv_block mapped
  refine ⟨read, ?_⟩
  refine ⟨_, .refl, rfl, rfl, live.scratch ?_, ?_⟩
  · intro j a b c
    simp (config := { decide := true }) only [put_apply, ↓reduceIte, a]
  · simp (config := { decide := true }) only [put_apply, ↓reduceIte]
    simp only [eq135]

end BtcLean.Impl.ISA.RV64.Verify.P2SH
