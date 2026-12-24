import BtcLean.Impl.ISA.RV64.WitnessHashSelect

/-!
  # The hash type branches of RV64 SignatureHash

  After the first copy the base type decides which hashes follow. The
  cache pointer is reloaded from its local slot after each memcpy.

  Checked claims:
  * NONE and SINGLE skip the copies of the sequence and output hashes.
  * SINGLE hashes one output exactly when the index names one.
  * Every path ends with the three slot addresses in S4, S7 and S6.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open CoreSha (Service library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cache w : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State} {x : UInt32}

/-- For NONE both masks give two. -/
private theorem none_masks (h : (w &&& 31 == 2) = true) : (w &&& 30 != w &&& 31) = false := by
  have : (w &&& 31#64 == 2#64) = true := h
  change (!(w &&& 30#64 == w &&& 31#64)) = false
  bv_decide

/-- SINGLE goes from the outpoint hash to the test of its index. -/
theorem baseSingle (h : Point sp m rs g 1024#64 t) (env : Env p sp t.mem)
    (kind : w.truncate 32 = x.toBitVec) (base : g 23 = w &&& 31) (part : g 18 = w &&& 30)
    (one : isSingle x = true) :
    CheckedArrives p t (fun u =>
      Point sp m rs (put g 23 (sp + 208#64)) 1872#64 u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r23 : r 23 = w &&& 31 := (kept 23 (by decide)).trans base
  have r18 : r 18 = w &&& 30 := (kept 18 (by decide)).trans part
  have two : (w &&& 30 != 2) = false := by rw [bne, partial_word kind, one]; rfl
  rv_window code ex
  simp only [top, r23, single_word kind, one, ↓reduceIte]
  refine ⟨env.first, ?_⟩
  rv_window code ex
  simp only [top, r18, two, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- NONE leaves the other two slots zero. -/
theorem baseNone (h : Point sp m rs g 1024#64 t) (env : Env p sp t.mem)
    (kind : w.truncate 32 = x.toBitVec) (base : g 23 = w &&& 31) (part : g 18 = w &&& 30)
    (same : g 22 = w &&& 31) (one : isSingle x = false) (none : isNone x = true) :
    CheckedArrives p t (fun u =>
      Point sp m rs (put (put g 24 2) 23 (sp + 208#64)) 1372#64 u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r23 : r 23 = w &&& 31 := (kept 23 (by decide)).trans base
  have r18 : r 18 = w &&& 30 := (kept 18 (by decide)).trans part
  have r22 : r 22 = w &&& 31 := (kept 22 (by decide)).trans same
  have two := none_masks ((none_word kind).trans none)
  rv_window code ex
  simp only [top, r23, single_word kind, one, Bool.false_eq_true, ↓reduceIte]
  refine ⟨env.first, ?_⟩
  rv_window code ex
  simp only [r23, none_word kind, none, ↓reduceIte]
  rv_window code ex
  simp only [top, r18, r22, two, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- For any other base type the cached sequence hash is passed to memcpy. -/
theorem sequencesCopy (h : Point sp m rs g 1024#64 t) (env : Env p sp t.mem)
    (kind : w.truncate 32 = x.toBitVec) (base : g 23 = w &&& 31)
    (slot : readLE t.mem sp 8 = cache) (one : isSingle x = false) (none : isNone x = false) :
    CheckedArrives p t (fun u =>
      Call .copy sp (put (put g 24 2) 23 (sp + 208#64)) (storeLE 8 t.mem sp cache) (sp + 208#64)
        1062#64 u ∧ u.regs 11 = cache + 193#64 ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r23 : r 23 = w &&& 31 := (kept 23 (by decide)).trans base
  replace slot : readLE mem sp 8 = cache := slot
  rv_window code ex
  simp only [top, slot, r23, single_word kind, one, Bool.false_eq_true, ↓reduceIte]
  refine ⟨env.first, ?_⟩
  rv_window code ex
  simp only [r23, none_word kind, none, Bool.false_eq_true, ↓reduceIte]
  rv_window code ex
  simp only [top]
  refine env.putFirst code ?_
  intro code
  rv_window code ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, by rv_saved kept⟩, rfl, rfl⟩

/-- After the sequence hash the routine goes on to the output hash. -/
theorem outputsNext (h : Point sp m rs g 1062#64 t) (env : Env p sp t.mem)
    (kind : w.truncate 32 = x.toBitVec) (part : g 18 = w &&& 30) (two : g 24 = 2)
    (slot : readLE t.mem sp 8 = cache) (all : (isSingle x || isNone x) = false) :
    CheckedArrives p t (fun u =>
      Point sp m rs (put g 22 (sp + 240#64)) 1324#64 u ∧ u.regs 17 = cache ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = w &&& 30 := (kept 18 (by decide)).trans part
  have r24 : r 24 = 2 := (kept 24 (by decide)).trans two
  replace slot : readLE mem sp 8 = cache := slot
  have other : (w &&& 30 != 2) = true := by rw [bne, partial_word kind, all]; rfl
  rv_window code ex
  simp only [top, slot, r18, r24, other, ↓reduceIte]
  exact ⟨env.first, _, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩

/-- The cached output hash is passed to memcpy. -/
theorem outputsCopy (h : Point sp m rs g 1324#64 t) (env : Env p sp t.mem)
    (a7 : t.regs 17 = cache) :
    CheckedArrives p t (fun u =>
      Call .copy sp (put g 22 (sp + 240#64)) t.mem (sp + 240#64) 1346#64 u ∧
        u.regs 11 = cache + 225#64 ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace a7 : r 17 = cache := a7
  rv_window code ex
  simp only [top, a7]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, by rv_saved kept⟩, rfl, rfl⟩

/-- The copy of the output hash joins the other paths. -/
theorem outputsJoin (h : Point sp m rs g 1346#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u => Point sp m rs g 1376#64 u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The paths without an output hash load the last two slot addresses. -/
theorem slotsJoin (h : Point sp m rs g 1368#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u =>
      Point sp m rs (put (put g 23 (sp + 208#64)) 22 (sp + 240#64)) 1376#64 u ∧
        u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_block code 1376
  simp only [top]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The paths with the second slot address load only the third. -/
theorem slotJoin (h : Point sp m rs g 1372#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u =>
      Point sp m rs (put g 22 (sp + 240#64)) 1376#64 u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_block code 1376
  simp only [top]
  exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- SINGLE hashes one output exactly when the index names one. -/
theorem singleTest {tx : Word} {i n : Nat} (h : Point sp m rs g 1872#64 t) (env : Env p sp t.mem)
    (body : g 21 = tx) (index : g 9 = word i) (small : i < 2 ^ 32)
    (first : DataAccess p.readable (tx + 24#64) 8) (last : DataAccess p.readable (tx + 32#64) 8)
    (gap : (readLE t.mem (tx + 32#64) 8).toNat = (readLE t.mem (tx + 24#64) 8).toNat + 40 * n)
    (count : n ≤ 2 ^ 17) (cell : DataAccess p.readable coreRV64InverseFiveBase 8)
    (inverse : readLE t.mem coreRV64InverseFiveBase 8 = 14757395258967641293) :
    CheckedArrives p t (fun u =>
      Point sp m rs g (if i < n then 1900#64 else 1368#64) u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r21 : r 21 = tx := (kept 21 (by decide)).trans body
  have r9 : r 9 = word i := (kept 9 (by decide)).trans index
  change (readLE mem (tx + 32) 8).toNat = (readLE mem (tx + 24) 8).toNat + 40 * n at gap
  change readLE mem (here + (2766684#64 + -1174)) 8 = _ at inverse
  have fits : (word i).toNat = i ∧ (word n).toNat = n := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  rv_window code ex
  simp only [r21, r9, inverse, Core.VectorCount.outputs gap count, fits, decide_eq_true_eq]
  refine ⟨first, last, cell, ?_⟩
  by_cases lt : i < n
  · simp only [lt, Nat.not_le.mpr lt, ↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩
  · simp only [lt, Nat.not_lt.mp lt, ↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
