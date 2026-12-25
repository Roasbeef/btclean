import BtcLean.Impl.ISA.RV64.CoreLaxSequence
import BtcLean.Impl.ISA.RV64.CoreSecpLibrary
import BtcLean.Impl.ISA.X86.EvalPubKeyZeros

/-!
  # The frame and the calls of the lax DER parser on RV64

  The parser clears a 64-byte pair and lets the compact parser initialize
  the result. After the headers it calls the compact parser again, with
  the two integers or with zeros after an overflow.

  Checked claims:
  * The prologue saves the caller's registers above the pair.
  * All three calls pass the context, the result pointer and the pair.
  * The epilogue checks the guard and restores the registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.same StackReads.foreign)
open X86.Eval.PubKey (cleared)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {sp cell back guard obj : Word}

/-- The words that the parser's epilogue reads. -/
def laxSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(72, guard), (88, g 23), (96, g 22), (104, g 21), (112, g 20), (120, g 19), (128, g 18),
    (136, g 9), (144, g 8), (152, back)]

/-- The registers of the parser: the length, the input, the result, the
guard, the pointer to the context and the pair. -/
def laxHeld (g : Nat → Word) (sp n data obj cell : Word) : Nat → Word
  | 8 => n
  | 9 => data
  | 18 => obj
  | 19 => cell
  | 20 => coreRV64SecpContextSlotBase
  | 21 => sp + 8#64
  | j => g j

/-- The table entry of the stack guard, relative to the function. -/
private theorem laxGuard : coreRV64ParseDerLaxBase + 7071596#64 = guardSlot := by
  decide

/-- The table entry of the pointer to the context, relative to the function. -/
private theorem laxEntry : coreRV64ParseDerLaxBase + 7081676#64 = contextEntry := by
  decide

/-- The prologue and the first call. -/
theorem laxEnter (linked : Linked p m) (room : Room p 49152 160 0 sp)
    (top : r 2 = sp + 160#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 49152) 49312 cell guard) (secp : SecpMapped p m)
    (entryGap : DisjointRead (sp - BitVec.ofNat 64 49152) 49312 contextEntry 8)
    (slotGap : DisjointRead (sp - BitVec.ofNat 64 49152) 49312 coreRV64SecpContextSlotBase 8) :
    CheckedArrives p ⟨laxRule + 0, r, m⟩ (fun t => ∃ low,
      Calling sp (laxHeld g sp (r 12) (r 11) (r 10) cell) (cleared low (sp + 8#64))
        coreRV64SecpParseCompactBase (laxRule + 82) t ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = r 10 ∧ t.regs 12 = sp + 8#64 ∧
      Changes (spots sp [(8, 152)]) m (cleared low (sp + 8#64)) ∧
      Slots (cleared low (sp + 8#64)) sp (laxSaved g guard back)) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  have s1 := seen.slotRead
  have s2 := seen.read
  have s3 := secp.entryRead
  have s4 := secp.slotRead
  rv_steps 19 linked ex room [top, laxGuard, laxEntry, seen.slot, seen.value, secp.entry,
    secp.slot, link, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
    StackReads.foreign entryGap, StackReads.foreign slotGap]
  refine ⟨_, .refl,
    (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 (storeLE 8 m (sp + 112#64) (r 20)) (sp + 128#64) (r 18)) (sp + 120#64) (r 19)) (sp
        + 104#64) (r 21)) (sp + 144#64) (r 8)) (sp + 136#64) (r 9)) (sp + 72#64) guard) (sp +
          152#64) back) (sp + 96#64) (r 22)) (sp + 88#64) (r 23)),
    ⟨?_, ?_, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only; decide
  · unfold cleared
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  · simp [saved, put_apply, laxHeld, kept]
  · unfold cleared
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
  · unfold cleared
    simp only [Slots, laxSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]

/-- Both integers fit. The parser passes the filled pair. -/
theorem laxMeasured {site : Word} (linked : Linked p m)
    (pair : r 21 = sp + 8#64) (result : r 18 = obj) (top : r 2 = sp)
    (slotAt : r 20 = coreRV64SecpContextSlotBase) (secp : SecpMapped p m)
    (path : (site = laxRule + 550 ∧ r 8 = 0) ∨ (site = laxRule + 316 ∧ r 23 = 0)) :
    CheckedArrives p ⟨site, r, m⟩ (fun t =>
      Calling sp (fun j => if j = 8 then 0 else r j) m coreRV64SecpParseCompactBase
        (laxRule + 564) t ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = obj ∧ t.regs 12 = sp + 8#64) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  have s4 := secp.slotRead
  rcases path with ⟨rfl, zero⟩ | ⟨rfl, zero⟩
  · rv_steps 2 linked ex linked [pair, result, slotAt, secp.slot, zero, bne_self_eq_false]
    refine ⟨_, .refl, ⟨?_, rfl, rfl, top, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only; decide
    · simp [saved, put_apply, zero]
  · rv_steps 4 linked ex linked [pair, result, slotAt, secp.slot, zero, bne_self_eq_false]
    refine ⟨_, .refl, ⟨?_, rfl, rfl, top, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only; decide
    · simp [saved, put_apply]

/-- The first integer is in its slot and the second is scanned. -/
theorem laxBetween (linked : Linked p m) {n : Nat} (count : r 23 = word n) (some : 0 < n)
    (small : n < 2 ^ 31) :
    CheckedArrives p ⟨laxRule + 316, r, m⟩ (fun t => t.pc = laxRule + 332 ∧ t.regs 8 = 0 ∧
      (∀ j ∈ 2 :: 3 :: 4 :: [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], t.regs j = r j) ∧
      t.mem = m) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  have test : (word n != 0#64) = true := by
    rw [bne, show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
    simpa using some.ne'
  rv_steps 1 linked ex linked [count, test] 332
  exact ⟨_, .refl, rfl, rfl, by simp [put_apply], rfl⟩

/-- An integer is too large. The parser passes zeros instead. -/
theorem laxReset {site : Word} (linked : Linked p m) (room : Room p 49152 160 0 sp)
    (top : r 2 = sp) (pair : r 21 = sp + 8#64) (result : r 18 = obj)
    (slotAt : r 20 = coreRV64SecpContextSlotBase) (secp : SecpMapped p m)
    (path : site = laxRule + 350 ∨ (site = laxRule + 550 ∧ r 8 = 1) ∨
      (site = laxRule + 564 ∧ r 10 = 0)) :
    CheckedArrives p ⟨site, r, m⟩ (fun t =>
      Calling sp r (cleared m (sp + 8#64)) coreRV64SecpParseCompactBase (laxRule + 392) t ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = obj ∧ t.regs 12 = sp + 8#64) := by
  have linked0 := linked
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  have s4 := secp.slotRead
  have main {q : Nat → Word} (same : ∀ j ∈ 2 :: saved, q j = r j) :
      CheckedArrives p ⟨laxRule + 350, q, m⟩ (fun t =>
      Calling sp r (cleared m (sp + 8#64)) coreRV64SecpParseCompactBase (laxRule + 392) t ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = obj ∧ t.regs 12 = sp + 8#64) := by
    have q2 := (same 2 (by simp)).trans top
    have q21 := (same 21 (by simp [saved])).trans pair
    have q18 := (same 18 (by simp [saved])).trans result
    have q20 := (same 20 (by simp [saved])).trans slotAt
    rv_steps 9 linked ex room [q2, q21, q18, q20, secp.slot]
    refine ⟨_, .refl, ⟨?_, ?_, rfl, q2, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only; decide
    · unfold cleared
      simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    · intro j mem
      rw [← same j (List.mem_cons_of_mem _ mem)]
      revert mem
      revert j
      simp [saved, put_apply]
  rcases path with rfl | ⟨rfl, over⟩ | ⟨rfl, over⟩
  · exact main fun _ _ => rfl
  · suffices CheckedArrives p ⟨laxRule + 550, r, m⟩ (fun t => t.pc = laxRule + 350 ∧
        t.mem = m ∧ ∀ j ∈ 2 :: saved, t.regs j = r j) by
      obtain ⟨t, path, pc, mem, same⟩ := this
      obtain ⟨pc0, q, m0⟩ := t
      dsimp only at *
      subst pc mem
      obtain ⟨w, path2, post⟩ := main same
      exact ⟨w, path.trans path2, post⟩
    rv_steps 1 linked ex linked [slotAt, secp.slot, over,
      show (1#64 != 0#64) = true from by decide] 350
    exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply]⟩
  · suffices CheckedArrives p ⟨laxRule + 564, r, m⟩ (fun t => t.pc = laxRule + 350 ∧
        t.mem = m ∧ ∀ j ∈ 2 :: saved, t.regs j = r j) by
      obtain ⟨t, path, pc, mem, same⟩ := this
      obtain ⟨pc0, q, m0⟩ := t
      dsimp only at *
      subst pc mem
      obtain ⟨w, path2, post⟩ := main same
      exact ⟨w, path.trans path2, post⟩
    rv_steps 1 linked ex linked [over, beq_self_eq_true] 350
    exact ⟨_, .refl, rfl, rfl, by simp [saved]⟩

/-- The parser reports success after either call. -/
theorem laxFinish {site : Word} (linked : Linked p m)
    (path : site = laxRule + 392 ∨ (site = laxRule + 564 ∧ r 10 = 1)) :
    CheckedArrives p ⟨site, r, m⟩ (fun t => t.pc = laxRule + 98 ∧ t.mem = m ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧ t.regs 10 = 1) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  rcases path with rfl | ⟨rfl, good⟩
  · rv_steps 1 linked ex linked [beq_self_eq_true] 98
    exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply], rfl⟩
  · rv_steps 2 linked ex linked [good, show (1#64 == 0#64) = false from by decide] 98
    exact ⟨_, .refl, rfl, rfl, by simp [saved, put_apply], rfl⟩

/-- The epilogue. -/
theorem laxLeave (linked : Linked p m) (room : Room p 49152 160 0 sp) (top : r 2 = sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 49152) 49312 cell guard) (hold : r 19 = cell)
    (saves : Slots m sp (laxSaved g guard back)) (even : back.toNat % 2 = 0)
    (kept : ∀ j ∈ [3, 4, 24, 25, 26, 27], r j = g j) :
    CheckedArrives p ⟨laxRule + 98, r, m⟩ (fun t => CallSite (sp + 160#64) g back t ∧
      t.mem = m ∧ t.regs 10 = r 10) := by
  have ex := (linked .laxDer).2
  replace linked := (linked .laxDer).1
  simp only [Code.base, Code.image] at linked ex
  have s2 := seen.read
  simp only [Slots, laxSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saves
  obtain ⟨s72, s88, s96, s104, s112, s120, s128, s136, s144, s152, -⟩ := saves
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at kept
  rv_steps 2 linked ex room [top, hold, seen.value, s72, s88, s96, s104, s112, s120, s128, s136,
    s144, s152, bne_self_eq_false]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, kept]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
