import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.X86.CheckSigDeleteReserve

/-!
  # Appending kept script bytes on x86-64

  The size field of the new script is raised first. A byte loop then
  copies the kept bytes behind the old ones.

  Checked claims:
  * The loop copies every byte and changes nothing else.
  * The spilled size field follows the stored one.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs src loc a : Word} {n k c i : Nat}

/-- A moved result gets its heap fields, and the copy starts. -/
theorem deleteFilled (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : DeleteCopy r g src n) (block : r 2 = a) (length : r 0 = word k) (want : r 1 = word c)
    (many : r 10 = word n) (field : readLE m (sp + 8#64) 4 = word k) (short : k ≤ 28)
    (big : c < 2 ^ 31) (small : n < 2 ^ 30) :
    CheckedArrives p ⟨delete + 759, r, f, m, fs⟩ (fun t => ∃ heap, DeleteCopy t.regs g src n ∧
      Calling sp fs t.regs heap (HeapService.move).base (delete + 209) t ∧ t.regs 2 = 0 ∧
      readLE heap sp 8 = a + word k ∧ readLE heap (sp + 80#64) 8 = a ∧
      readLE heap (sp + 88#64) 4 = word c ∧ readLE heap (sp + 108#64) 4 = word (k + 29) ∧
      Changes (spots sp [(0, 8), (80, 12), (108, 4)]) m heap) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have lowc := Counts.low (n := c) (by omega)
  have lowk := Counts.low (n := k) (by omega)
  have low := Counts.low (n := k + 29) (by omega)
  have signed := Counts.signed (n := n) (by omega)
  have bias : word k + 29#64 = word (k + 29) := Counts.add k 29
  obtain ⟨first, count, last, kept⟩ := copy
  x86_walk linked ex room [top, want, length, many, field, block, lowc, low, bias, signed]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, rfl, by rw [linkSlot_eq],
    ?_, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [put_apply, first]
  · simp [put_apply, count]
  · simp [put_apply, last]
  · simpa [put_apply] using kept
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply]
  · x86_norm [word]
  · x86_norm [word]
  · x86_norm [lowc]
  · x86_norm [lowk, bias, low]
  · spot_changes

/-- The size field counts the new bytes before they arrive. -/
theorem deleteCount (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : DeleteCopy r g src n) (place : readLE m sp 8 = loc)
    (field : readLE m (sp + 108#64) 4 = word k) (small : k + n < 2 ^ 32) :
    CheckedArrives p ⟨delete + 209, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 0 then delete + 265 else delete + 240) ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      (∀ j ∈ [13, 14, 15], t.regs j = g j) ∧
      (n ≠ 0 → t.regs 3 = src ∧ t.regs 11 = loc ∧ t.regs 0 = word 0 ∧ t.regs 12 = word n) ∧
      readLE t.mem (sp + 8#64) 4 = word (k + n) ∧ readLE t.mem (sp + 108#64) 4 = word (k + n) ∧
      Changes (spots sp [(8, 4), (108, 4)]) m t.mem) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have low := Counts.low (n := k) (by omega)
  have lown := Counts.low (n := n) (by omega)
  have low2 := Counts.low (n := k + n) (by omega)
  have total : word n + word k = word (k + n) := by rw [Counts.add, Nat.add_comm]
  obtain ⟨first, count, last, kept⟩ := copy
  x86_steps 3 linked ex room [top, field, count, low, lown, low2, total, last, first, place]
  by_cases none : n = 0
  · subst none
    simp only [word, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, ?_, by simp, ?_, ?_, ?_⟩
    · simp [put_apply, top]
    · simpa [put_apply] using kept
    · x86_norm [low2]
    · x86_norm [low2]
    · spot_changes
  · rw [Counts.differ src (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, none]
    x86_steps 1 linked ex room [top, first, last, place, Counts.distance] 240
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
      ?_⟩
    · simp [put_apply, top]
    · simpa [put_apply] using kept
    · simp [put_apply, first]
    · simp [put_apply]
    · simp [put_apply, word]
    · simp [put_apply]
    · x86_norm [low2]
    · x86_norm [low2]
    · spot_changes

/-- The registers of one loop iteration. -/
private structure Loop (r : Nat → Word) (loc src : Word) (n i : Nat) : Prop where
  source : r 3 = src
  dest : r 11 = loc
  index : r 0 = word i
  length : r 12 = word n

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- One iteration copies one byte and tests for the end. -/
private theorem copyStep (linked : Linked p heap) (reg : Loop r loc src n i) (lt : i < n)
    (small : n < 2 ^ 32) (read : UserSpan p.readable src n)
    (write : UserSpan p.writable loc n) :
    CheckedArrives p ⟨delete + 240, r, f, heap, fs⟩ (fun t =>
      t.pc = (if i + 1 = n then delete + 257 else delete + 240) ∧ t.fsBase = fs ∧
      (∃ v : Word, v.truncate 8 = heap (src + word i) ∧
        t.mem = storeLE 1 heap (loc + word i) v) ∧
      Loop t.regs loc src n (i + 1) ∧ ∀ j ∈ [4, 13, 14, 15], t.regs j = r j) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨source, dest, index, length⟩ := reg
  have next : word i + 1#64 = word (i + 1) := Counts.add i 1
  x86_block linked
  simp only [source, dest, index, BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  refine ⟨read.field i 1 (by omega), store_next linked ex (write.field i 1 (by omega))
    fun linked => ?_⟩
  x86_block linked
  x86_norm [index, length, next]
  rw [Counts.same (by omega) (by omega)]
  have pc : (if (!decide (n = i + 1)) = true then coreAMD64FindAndDeleteBase + 240#64
      else coreAMD64FindAndDeleteBase + 257#64) =
      if i + 1 = n then delete + 257 else delete + 240 := by
    by_cases h : i + 1 = n
    · simp [h]
    · simp [h, Ne.symm h]
  rw [pc]
  have user : (if i + 1 = n then delete + 257 else delete + 240).toNat < 2 ^ 47 := by
    split <;> decide
  exact ⟨user, _, .refl, rfl, rfl, ⟨_, byte_low _, rfl⟩, ⟨source, dest, rfl, length⟩,
    by simp [put_apply]⟩

/-- From a nonempty range the loop reaches +257 with a complete copy. -/
theorem deleteLoop (linked : Linked p m) (source : r 3 = src) (dest : r 11 = loc)
    (index : r 0 = word 0) (length : r 12 = word n) (pos : 0 < n) (small : n < 2 ^ 32)
    (read : UserSpan p.readable src n) (write : UserSpan p.writable loc n)
    (apart : DisjointRead loc n src n) :
    CheckedArrives p ⟨delete + 240, r, f, m, fs⟩ (fun t => t.pc = delete + 257 ∧ t.fsBase = fs ∧
      ByteCopy m t.mem loc src n n ∧ ∀ j ∈ [4, 13, 14, 15], t.regs j = r j) := by
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨delete + 240, r, f, m, fs⟩ t ∧
      t.pc = (if i = n then delete + 257 else delete + 240) ∧ t.fsBase = fs ∧
      ByteCopy m t.mem loc src n i ∧ Loop t.regs loc src n i ∧
      ∀ j ∈ [4, 13, 14, 15], t.regs j = r j by
    obtain ⟨t, path, pc, tls, copied, -, kept⟩ := this n le_rfl
    exact ⟨by dsimp only; decide, t, path, pc.trans (ite_eq_left rfl), tls, copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, rfl, .start, ⟨source, dest, index, length⟩,
      fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, reg, kept⟩ := ih (by omega)
    obtain rfl : c = delete + 240 := pc.trans (ite_eq_right (by omega))
    obtain rfl : fs' = fs := tls
    obtain ⟨-, t, step, pc', tls', ⟨v, value, mem⟩, reg', kept'⟩ :=
      copyStep (fs := fs') (f := f') (linked.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) reg (by omega) small read write
    refine ⟨t, path.trans step, pc', tls', ?_, reg', fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

/-- The spill is refreshed from the size field. -/
theorem deleteRefresh (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (field : readLE m (sp + 108#64) 4 = word k) (small : k < 2 ^ 32) :
    CheckedArrives p ⟨delete + 257, r, f, m, fs⟩ (fun t => t.pc = delete + 265 ∧ t.fsBase = fs ∧
      (∀ j ∈ [4, 13, 14, 15], t.regs j = r j) ∧ t.mem = storeLE 4 m (sp + 8#64) (word k)) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have low := Counts.low small
  x86_steps 1 linked ex room [top, field, low] 265
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply], rfl⟩

end BtcLean.Impl.ISA.X86.CheckSig
