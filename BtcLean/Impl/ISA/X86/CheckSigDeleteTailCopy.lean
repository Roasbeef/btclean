import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.X86.CheckSigDeleteTailReserve

/-!
  # Copying the unread rest and storing the result on x86-64

  FindAndDelete counts and copies the unread rest. It then frees the old
  script's block and moves its local object into the caller's.

  Checked claims:
  * The loop copies each byte of the rest.
  * The old block is freed only if there is one.
  * The caller's object receives all 32 bytes of the local one.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs src loc script data : Word} {n k i cap found : Nat}

/-- The rest is counted. An empty rest needs no copy. -/
private theorem tailCount (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : TailCopy r src n found) (place : readLE m sp 8 = loc)
    (field : readLE m (sp + 108#64) 4 = word k) (small : k + n < 2 ^ 32) :
    CheckedArrives p ⟨delete + 968, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 0 then delete + 1010 else delete + 990) ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 13 = word found ∧ t.regs 5 = word (k + n) ∧
      (n ≠ 0 → t.regs 3 = src ∧ t.regs 1 = loc ∧ t.regs 0 = word 0 ∧ t.regs 15 = word n) ∧
      t.mem = storeLE 4 m (sp + 108#64) (word (k + n))) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have low := Counts.low (n := k) (by omega)
  have lown := Counts.low (n := n) (by omega)
  have low2 := Counts.low (n := k + n) (by omega)
  have total : word n + word k = word (k + n) := by rw [Counts.add, Nat.add_comm]
  obtain ⟨first, count, wide, found, last⟩ := copy
  x86_steps 2 linked ex room [top, field, count, low, lown, low2, total, last, first, place]
  by_cases none : n = 0
  · subst none
    simp only [word, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, ?_, ?_, by simp, rfl⟩ <;>
      simp [put_apply, *]
  · rw [Counts.differ src (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, none]
    x86_steps 1 linked ex room [top, first, last, place, Counts.distance] 990
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩,
      rfl⟩ <;> simp [put_apply, word, *]

/-- The registers of one loop iteration. -/
private structure Loop (r : Nat → Word) (loc src : Word) (n i : Nat) : Prop where
  source : r 3 = src
  dest : r 1 = loc
  index : r 0 = word i
  length : r 15 = word n

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- One iteration copies one byte and tests for the end. -/
private theorem copyStep (linked : Linked p heap) (reg : Loop r loc src n i) (lt : i < n)
    (small : n < 2 ^ 32) (read : UserSpan p.readable src n)
    (write : UserSpan p.writable loc n) :
    CheckedArrives p ⟨delete + 990, r, f, heap, fs⟩ (fun t =>
      t.pc = (if i + 1 = n then delete + 1006 else delete + 990) ∧ t.fsBase = fs ∧
      (∃ v : Word, v.truncate 8 = heap (src + word i) ∧
        t.mem = storeLE 1 heap (loc + word i) v) ∧
      Loop t.regs loc src n (i + 1) ∧ ∀ j ∈ [4, 13], t.regs j = r j) := by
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
  have pc : (if (!decide (n = i + 1)) = true then coreAMD64FindAndDeleteBase + 990#64
      else coreAMD64FindAndDeleteBase + 1006#64) =
      if i + 1 = n then delete + 1006 else delete + 990 := by
    by_cases h : i + 1 = n
    · simp [h]
    · simp [h, Ne.symm h]
  rw [pc]
  have user : (if i + 1 = n then delete + 1006 else delete + 990).toNat < 2 ^ 47 := by
    split <;> decide
  exact ⟨user, _, .refl, rfl, rfl, ⟨_, byte_low _, rfl⟩, ⟨source, dest, rfl, length⟩,
    by simp [put_apply]⟩

/-- From a nonempty range the loop reaches +1006 with a complete copy. -/
private theorem tailLoop (linked : Linked p m) (source : r 3 = src) (dest : r 1 = loc)
    (index : r 0 = word 0) (length : r 15 = word n) (pos : 0 < n) (small : n < 2 ^ 32)
    (read : UserSpan p.readable src n) (write : UserSpan p.writable loc n)
    (apart : DisjointRead loc n src n) :
    CheckedArrives p ⟨delete + 990, r, f, m, fs⟩ (fun t => t.pc = delete + 1006 ∧ t.fsBase = fs ∧
      ByteCopy m t.mem loc src n n ∧ ∀ j ∈ [4, 13], t.regs j = r j) := by
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨delete + 990, r, f, m, fs⟩ t ∧
      t.pc = (if i = n then delete + 1006 else delete + 990) ∧ t.fsBase = fs ∧
      ByteCopy m t.mem loc src n i ∧ Loop t.regs loc src n i ∧
      ∀ j ∈ [4, 13], t.regs j = r j by
    obtain ⟨t, path, pc, tls, copied, -, kept⟩ := this n le_rfl
    exact ⟨by dsimp only; decide, t, path, pc.trans (ite_eq_left rfl), tls, copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, rfl, .start, ⟨source, dest, index, length⟩,
      fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, reg, kept⟩ := ih (by omega)
    obtain rfl : c = delete + 990 := pc.trans (ite_eq_right (by omega))
    obtain rfl : fs' = fs := tls
    obtain ⟨-, t, step, pc', tls', ⟨v, value, mem⟩, reg', kept'⟩ :=
      copyStep (fs := fs') (f := f') (linked.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) reg (by omega) small read write
    refine ⟨t, path.trans step, pc', tls', ?_, reg', fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

/-- The new size field is loaded again. -/
private theorem tailReload (linked : Linked p m) (room : StackRoom p 4112 192 0 sp)
    (top : r 4 = sp) (field : readLE m (sp + 108#64) 4 = word k) (small : k < 2 ^ 32) :
    CheckedArrives p ⟨delete + 1006, r, f, m, fs⟩ (fun t => t.pc = delete + 1010 ∧
      t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 13 = r 13 ∧ t.regs 5 = word k ∧ t.mem = m) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have low := Counts.low small
  x86_steps 1 linked ex room [top, field, low] 1010
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply, top],
    by simp [put_apply], by simp [put_apply], rfl⟩

/-- The rest is counted and copied. -/
theorem tailRest (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (copy : TailCopy r src n found) (place : readLE m sp 8 = loc)
    (field : readLE m (sp + 108#64) 4 = word k) (small : k + n < 2 ^ 32)
    (read : UserSpan p.readable src n) (write : UserSpan p.writable loc n)
    (apart : DisjointRead loc n src n) (gap : DisjointRead loc n (sp + 108#64) 4) :
    CheckedArrives p ⟨delete + 968, r, f, m, fs⟩ (fun t => t.pc = delete + 1010 ∧
      t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 13 = word found ∧ t.regs 5 = word (k + n) ∧
      ∃ mid, Changes [(sp + 108#64, 4)] m mid ∧ readLE mid (sp + 108#64) 4 = word (k + n) ∧
        ByteCopy mid t.mem loc src n n) := by
  obtain ⟨-, t1, path1, pc1, tls1, top1, found1, size1, regs1, mem1⟩ := tailCount (f := f)
    (fs := fs) linked room top copy place field small
  have keep1 : Changes [(sp + 108#64, 4)] m t1.mem := by
    rw [mem1]
    exact .store (base := sp + 108#64) (size := 4) (off := 0) (by simp) (by decide) (by simp) _ _
  have field1 : readLE t1.mem (sp + 108#64) 4 = word (k + n) := by
    rw [mem1, StackReads.four, Counts.low small]
  by_cases none : n = 0
  · subst none
    exact ⟨by dsimp only; decide, t1, path1, pc1.trans (ite_eq_left rfl), tls1, top1, found1,
      size1, t1.mem, keep1, field1, .start⟩
  obtain ⟨regs3, regs2, regs0, regs15⟩ := regs1 none
  have linked1 := linked.trace path1
  obtain ⟨pc1', r1, f1, m1, fs1⟩ := t1
  dsimp only at *
  obtain rfl : pc1' = delete + 990 := pc1.trans (ite_eq_right none)
  subst tls1
  obtain ⟨-, t2, path2, pc2, tls2, copied, kept2⟩ := tailLoop (f := f1) (fs := fs1) linked1
    regs3 regs2 regs0 regs15 (by omega) (by omega) read write apart
  have linked2 := linked1.trace path2
  have field2 := (copied.changes.read (.single gap)).trans field1
  obtain ⟨pc2', r2, f2, m2, fs2⟩ := t2
  dsimp only at *
  subst pc2 tls2
  obtain ⟨-, t3, path3, pc3, tls3, top3, found3, size3, mem3⟩ := tailReload (f := f2) (fs := fs2)
    linked2 room ((kept2 4 (by simp)).trans top1) field2 small
  exact ⟨by dsimp only; decide, t3, path1.trans (path2.trans path3), pc3, tls3,
    top3.trans ((kept2 4 (by simp)).trans top1), found3.trans ((kept2 13 (by simp)).trans found1),
    size3, m1, keep1, field1, mem3 ▸ copied⟩

/-- The old script's block is freed if there is one. -/
theorem tailRelease (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (ref : readLE m (sp + 16#64) 8 = script) (access : UserSpan p.readable script 32)
    (cap : Nat) (len : Nat) (field : readLE m (script + 28#64) 4 = word (sizeField cap len))
    (inline : cap = 0 → len ≤ 28) (small : len < 2 ^ 31)
    (ptr : cap ≠ 0 → readLE m script 8 = data) :
    CheckedArrives p ⟨delete + 1010, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = delete + 1025 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
        t.regs 13 = r 13 ∧ t.mem = m
      else Calling sp fs r m (HeapService.free).base (delete + 1328) t ∧ t.regs 7 = data) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a28 : UserSpan p.readable (script + 28#64) 4 := access.field 28 4 (by decide)
  have a0 : UserSpan p.readable script 8 := by simpa using access.field 0 8 (by decide)
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have low := Counts.low (n := len) (by omega)
    have value := Counts.value (n := len) (by omega)
    have direct := Counts.inline (n := len) (by omega)
    x86_steps 1 linked ex room [top, ref, field, low, value, direct, short, Counts.low28,
      decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 1025
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩ <;> simp [put_apply, top]
  · rw [sizeField, ite_eq_right none] at field
    have ptr := ptr none
    have low := Counts.low (n := len + 29) (by omega)
    have value := Counts.value (n := len + 29) (by omega)
    have direct := Counts.inline (n := len + 29) (by omega)
    x86_steps 2 linked ex room [top, ref, field, ptr, low, value, direct, Counts.biased,
      Counts.low28, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 1025
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    refine ⟨⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]

/-- Without a match the result is dropped and its block freed. -/
theorem tailDrop (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (none : r 13 = word 0) (len : Nat)
    (spill : readLE m (sp + 8#64) 4 = word (sizeField cap len))
    (inline : cap = 0 → len ≤ 28) (small : len < 2 ^ 31)
    (ptr : cap ≠ 0 → readLE m (sp + 80#64) 8 = data) :
    CheckedArrives p ⟨delete + 895, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = delete + 1095 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.mem = m
      else Calling sp fs r m (HeapService.free).base (delete + 1153) t ∧ t.regs 7 = data) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have low0 := Counts.low (n := 0) (by omega)
  have match_ : (word 0 == 0#64) = true := by decide
  by_cases zero : cap = 0
  · have short := inline zero
    rw [sizeField, ite_eq_left zero] at spill
    have low := Counts.low (n := len) (by omega)
    have value := Counts.value (n := len) (by omega)
    have direct := Counts.inline (n := len) (by omega)
    x86_steps 2 linked ex room [top, none, low0, match_, spill, low, value, direct, short,
      Counts.low28, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 1095
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_left zero]
    exact ⟨rfl, rfl, by simp [top], rfl⟩
  · rw [sizeField, ite_eq_right zero] at spill
    have ptr := ptr zero
    have low := Counts.low (n := len + 29) (by omega)
    have value := Counts.value (n := len + 29) (by omega)
    have direct := Counts.inline (n := len + 29) (by omega)
    x86_steps 3 linked ex room [top, none, low0, match_, spill, ptr, low, value, direct,
      Counts.biased, Counts.low28, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 1095
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_right zero]
    refine ⟨⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]

/-- Two vector moves and the size field cover the object. -/
private theorem objectMoves (apart : DisjointRead script 32 (sp + 80#64) 32)
    (field : readLE m (sp + 108#64) 4 = word k) :
    PieceCopy m (storeLE 8 (storeLE 8 (storeLE 4 (storeLE 8 (storeLE 8 m script
      (readLE m (sp + 80#64) 8)) (script + 8#64) (readLE m (sp + 88#64) 8)) (script + 28#64)
        (word k)) (script + 12#64) (readLE m (sp + 92#64) 8)) (script + 20#64)
          (readLE m (sp + 100#64) 8)) script (sp + 80#64) 32 fun _ => True := by
  have step {mid : Memory} {done : Nat → Prop} (o w : Nat) (small : w ≤ 8) (fit : o + w ≤ 32)
      (h : PieceCopy m mid script (sp + 80#64) 32 done) :=
    h.changes.read (.single (apart.field o w fit)) ▸ h.move apart small fit (by decide)
  have c1 := step 0 8 (by decide) (by decide) .start
  have c2 := step 8 8 (by decide) (by decide) c1
  have c3 := step 28 4 (by decide) (by decide) c2
  have c4 := step 12 8 (by decide) (by decide) c3
  have c5 := step 20 8 (by decide) (by decide) c4
  have all := c5.all (by omega)
  simp only [word, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at all ⊢
  simpa only [field] using all

/-- The local object moves into the caller's. -/
theorem tailObject (linked : Linked p m) (room : StackRoom p 4112 192 0 sp) (top : r 4 = sp)
    (ref : readLE m (sp + 16#64) 8 = script) (access : UserSpan p.writable script 32)
    (apart : DisjointRead script 32 (sp + 80#64) 32) (size : r 5 = word k) (small : k < 2 ^ 32)
    (field : readLE m (sp + 108#64) 4 = word k) :
    CheckedArrives p ⟨delete + 1025, r, f, m, fs⟩ (fun t => t.pc = delete + 1095 ∧
      t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 13 = r 13 ∧
      PieceCopy m t.mem script (sp + 80#64) 32 fun _ => True) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have even : (sp + 80#64).toNat % 16 = 0 := room.vector 80 (by decide)
  have low := Counts.low small
  x86_block linked 1095
  x86_norm [top, ref, even, ↓reduceIte, true_and]
  refine ⟨by stack_access room, by stack_access room, ?_⟩
  simp (disch := decide) only [put_apply, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff,
    ↓reduceIte, top]
  refine ⟨by stack_access room, vector_next linked ex (access.head 16 (by decide))
    fun linked => ?_⟩
  x86_block linked 1095
  x86_norm [size, low]
  refine store_next linked ex (access.field 28 4 (by decide)) fun linked => ?_
  x86_block linked 1095
  x86_norm [size, low]
  refine vector_next linked ex (access.field 12 16 (by decide)) fun linked => ?_
  x86_block linked 1095
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply, top],
    by simp [put_apply], ?_⟩
  exact objectMoves apart field

end BtcLean.Impl.ISA.X86.CheckSig
