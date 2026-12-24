import BtcLean.Impl.ISA.RV64.WitnessHashFields
import BtcLean.Impl.ISA.RV64.WitnessHashOperands
import BtcLean.Impl.ISA.Core.VectorCount

/-!
  # Choosing the three hashes in RV64 SignatureHash

  With a prepared cache the routine copies the cached hashes that the
  hash type calls for and leaves the others zero. SINGLE leaves the
  output hash to a separate block when its output exists. The cache
  pointer is in a caller-saved register, so it is stored in the first
  local slot across each memcpy.

  Checked claims:
  * The three masks agree with the Lean flag tests for every 32-bit
    hash type.
  * Each block selects the next copy or the constructor.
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

private theorem bits (x k n : UInt32) :
    (x &&& k == n) = (x.toBitVec &&& k.toBitVec == n.toBitVec) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← UInt32.toBitVec_inj]
  simp

/-- The mask 0x80 selects ANYONECANPAY. -/
theorem anyone_word (h : w.truncate 32 = x.toBitVec) :
    (w &&& 128 != 0) = anyoneCanPay x := by
  rw [anyoneCanPay, bne, bne, bits x 0x80 0, ← h]
  change (!(w &&& 128#64 == 0#64)) = !(w.truncate 32 &&& 128#32 == 0#32)
  bv_decide

/-- The mask 0x1e gives two exactly for NONE and SINGLE. -/
theorem partial_word (h : w.truncate 32 = x.toBitVec) :
    (w &&& 30 == 2) = (isSingle x || isNone x) := by
  rw [isSingle, isNone, baseType, bits x 0x1f 3, bits x 0x1f 2, ← h]
  change (w &&& 30#64 == 2#64) =
    ((w.truncate 32 &&& 31#32 == 3#32) || (w.truncate 32 &&& 31#32 == 2#32))
  bv_decide

/-- The five-bit base type is three exactly for SINGLE. -/
theorem single_word (h : w.truncate 32 = x.toBitVec) : (w &&& 31 == 3) = isSingle x := by
  rw [isSingle, baseType, bits x 0x1f 3, ← h]
  change (w &&& 31#64 == 3#64) = (w.truncate 32 &&& 31#32 == 3#32)
  bv_decide

/-- The five-bit base type is two exactly for NONE. -/
theorem none_word (h : w.truncate 32 = x.toBitVec) : (w &&& 31 == 2) = isNone x := by
  rw [isNone, baseType, bits x 0x1f 2, ← h]
  change (w &&& 31#64 == 2#64) = (w.truncate 32 &&& 31#32 == 2#32)
  bv_decide

/-- For a cache pointer that is not null the first block clears the
three slots, reads the hash type and splits it into its two masks. -/
theorem clearSite (h : Point sp m rs g 942#64 t) (env : Env p sp t.mem)
    (slot : readLE t.mem (sp + 48#64) 8 = w) (some : t.regs 17 ≠ 0) :
    CheckedArrives p t (fun u => u.pc = here + 980#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = put g 18 (w &&& 30) j) ∧ u.regs 17 = t.regs 17 ∧
      u.regs 15 = w &&& 128 ∧ u.mem = blank t.mem sp) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace slot : readLE mem (sp + 48) 8 = w := slot
  have live : (r 17 == 0) = false := beq_eq_false_iff_ne.mpr some
  rv_window code ex
  simp only [top, slot]
  refine ⟨env.get (by decide), ?_⟩
  rv_frame env code ex with [top]
  simp only [live, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, .refl, rfl, top, by rv_saved kept, rfl, rfl, ?_⟩
  simp only [blank, put32, BitVec.add_assoc, BitVec.reduceAdd]
  rfl

/-- The ready byte is loaded and ANYONECANPAY takes a separate path. -/
theorem readyTest (h : Point sp m rs g 980#64 t) (env : Env p sp t.mem)
    (kind : w.truncate 32 = x.toBitVec) (a5 : t.regs 15 = w &&& 128) (a7 : t.regs 17 = cache)
    (ready : readLE t.mem (cache + 257#64) 1 = 1) (read : Span p.readable (cache + 257#64) 1) :
    CheckedArrives p t (fun u =>
      Point sp m rs g (if anyoneCanPay x then 1306#64 else 988#64) u ∧
      u.regs 14 = 1 ∧ u.regs 17 = cache ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace ready : readLE mem (cache + 257) 1 = 1 := ready
  replace a5 : r 15 = _ := a5
  replace a7 : r 17 = cache := a7
  rv_window code ex
  simp only [a5, a7, ready, anyone_word kind]
  refine ⟨⟨Nat.mod_one _, read⟩, ?_⟩
  cases anyoneCanPay x
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, a7, rfl⟩

/-- With ANYONECANPAY the masked type selects between the output hash
and the test for SINGLE. -/
theorem anyoneTest (h : Point sp m rs g 1306#64 t) (env : Env p sp t.mem)
    (kind : w.truncate 32 = x.toBitVec) (part : g 18 = w &&& 30) (ready : t.regs 14 = 1) :
    CheckedArrives p t (fun u =>
      (if isSingle x || isNone x then Point sp m rs g 1354#64 u
        else Point sp m rs (put (put g 20 (sp + 176#64)) 23 (sp + 208#64)) 1324#64 u) ∧
      u.regs 17 = t.regs 17 ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = w &&& 30 := (kept 18 (by decide)).trans part
  replace ready : r 14 = 1 := ready
  rv_window code ex
  simp only [r18, partial_word kind]
  cases isSingle x || isNone x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rv_window code ex
    simp (config := { decide := true }) only [top, ready, ↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl, rfl⟩

/-- The ANYONECANPAY path reloads the hash type to test for SINGLE. -/
theorem baseReload (h : Point sp m rs g 1354#64 t) (env : Env p sp t.mem)
    (kind : w.truncate 32 = x.toBitVec) (slot : readLE t.mem (sp + 48#64) 8 = w) :
    CheckedArrives p t (fun u =>
      Point sp m rs (put g 20 (sp + 176#64)) (if isSingle x then 1872#64 else 1368#64) u ∧
      u.mem = t.mem) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, change⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace slot : readLE mem (sp + 48) 8 = w := slot
  rv_window code ex
  simp only [top, slot, single_word kind]
  refine ⟨env.get (by decide), ?_⟩
  cases isSingle x
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The registers at the first copy. S4 addresses the slot of the
outpoint hash, and S6 and S7 hold the base type. -/
def basing (g : Nat → Word) (sp w : Word) : Nat → Word :=
  put (put (put g 23 (w &&& 31)) 22 (w &&& 31)) 20 (sp + 176#64)

/-- The cached outpoint hash is passed to memcpy. -/
theorem prevoutsCopy (h : Point sp m rs g 988#64 t) (env : Env p sp t.mem)
    (slot : readLE t.mem (sp + 48#64) 8 = w) (ready : t.regs 14 = 1) (a7 : t.regs 17 = cache) :
    CheckedArrives p t (fun u =>
      Call .copy sp (basing g sp w) (storeLE 8 t.mem sp cache) (sp + 176#64) 1024#64 u ∧
        u.regs 11 = cache + 161#64 ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace slot : readLE mem (sp + 48) 8 = w := slot
  replace ready : r 14 = 1 := ready
  replace a7 : r 17 = cache := a7
  rv_window code ex
  simp only [top, slot, ready]
  refine ⟨env.get (by decide), ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  rv_window code ex
  simp only [top, a7]
  refine env.putFirst code ?_
  intro code
  rv_window code ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl,
    by rv_writes kept with [basing, put_apply]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
