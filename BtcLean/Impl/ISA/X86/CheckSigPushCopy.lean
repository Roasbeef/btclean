import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.X86.CheckSigPushReserve

/-!
  # Copying the signature into its push on x86-64

  The size field is raised first. Then a loop copies the signature one
  byte at a time, and the epilogue returns the object.

  Checked claims:
  * The loop copies every signature byte and changes nothing else.
  * The function returns the object with the caller's registers restored.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs obj ptr loc guard back : Word} {n k i : Nat}

/-- The size field counts the new bytes before they arrive. -/
theorem pushCount (code : Linked p m) (live : PushLive r obj loc ptr n)
    (read : UserSpan p.readable obj 32) (write : UserSpan p.writable obj 32)
    (field : readLE m (obj + 28#64) 4 = word k) (small : k + n < 2 ^ 32) :
    CheckedArrives p ⟨push + 150, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 0 then push + 194 else push + 176) ∧ t.fsBase = fs ∧
      t.mem = storeLE 4 m (obj + 28#64) (word (k + n)) ∧ PushLive t.regs obj loc ptr n ∧
      t.regs 0 = word 0 ∧ t.regs 1 = word n ∧ t.regs 4 = r 4) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨dst, place, first, count, last⟩ := live
  have low := Counts.low (n := k) (by omega)
  have low2 := Counts.low (n := n) (by omega)
  have low3 := Counts.low (n := k + n) (by omega)
  have total : word k + word n = word (k + n) := Counts.add _ _
  x86_block code
  x86_norm [dst, field, count, low, low2, low3, total]
  refine ⟨⟨read.at_ 28 4 (by decide), write.at_ 28 4 (by decide)⟩, ?_⟩
  replace code := code.afterStore 4 (word (k + n)) ((write.at_ 28#64 4 (by decide)).apart ex)
  x86_block code 176
  x86_norm [first, last, Counts.distance]
  by_cases none : n = 0
  · subst none
    simp only [word, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, ⟨dst, place, first, count, last⟩, rfl,
      rfl, by simp [put_apply]⟩
  · rw [show (ptr == ptr + word n) = false from
      (Bool.beq_comm ..).trans (Counts.differ ptr (by omega) (by omega))]
    simp only [Bool.false_eq_true, ↓reduceIte, none]
    x86_block code 176
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, ⟨dst, place, first, count, last⟩, rfl,
      rfl, by simp [put_apply]⟩

/-- The registers of one loop iteration. -/
private structure Loop (r : Nat → Word) (loc ptr : Word) (n i : Nat) : Prop where
  source : r 12 = ptr
  dest : r 5 = loc
  index : r 0 = word i
  length : r 1 = word n

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- One iteration copies one byte and tests for the end. -/
private theorem copyStep (code : Linked p heap) (reg : Loop r loc ptr n i) (lt : i < n)
    (small : n < 2 ^ 32) (read : UserSpan p.readable ptr n)
    (write : UserSpan p.writable loc n) :
    CheckedArrives p ⟨push + 176, r, f, heap, fs⟩ (fun t =>
      t.pc = (if i + 1 = n then push + 194 else push + 176) ∧ t.fsBase = fs ∧
      (∃ v : Word, v.truncate 8 = heap (ptr + word i) ∧
        t.mem = storeLE 1 heap (loc + word i) v) ∧
      Loop t.regs loc ptr n (i + 1) ∧ ∀ j ∈ [3, 4], t.regs j = r j) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨source, dest, index, length⟩ := reg
  have next : word i + 1#64 = word (i + 1) := Counts.add i 1
  x86_block code
  simp only [source, dest, index, BitVec.zero_add, BitVec.add_zero, BitVec.ofNat_eq_ofNat]
  refine ⟨read.field i 1 (by omega), store_next code ex (write.field i 1 (by omega))
    fun code => ?_⟩
  x86_block code
  x86_norm [index, length, next]
  rw [Counts.same (by omega) (by omega)]
  have pc : (if (!decide (i + 1 = n)) = true then coreAMD64BuildSignatureScriptBase + 176#64
      else coreAMD64BuildSignatureScriptBase + 194#64) =
      if i + 1 = n then push + 194 else push + 176 := by
    by_cases h : i + 1 = n <;> simp [h]
  rw [pc]
  have user : (if i + 1 = n then push + 194 else push + 176).toNat < 2 ^ 47 := by
    split <;> decide
  exact ⟨user, _, .refl, rfl, rfl, ⟨_, byte_low _, rfl⟩, ⟨source, dest, rfl, length⟩,
    by simp [put_apply]⟩

/-- From a nonempty range the loop reaches +194 with a complete copy. -/
theorem pushLoop (code : Linked p m) (source : r 12 = ptr) (dest : r 5 = loc) (index : r 0 = word 0)
    (length : r 1 = word n) (pos : 0 < n) (small : n < 2 ^ 32)
    (read : UserSpan p.readable ptr n) (write : UserSpan p.writable loc n)
    (apart : DisjointRead loc n ptr n) :
    CheckedArrives p ⟨push + 176, r, f, m, fs⟩ (fun t => t.pc = push + 194 ∧ t.fsBase = fs ∧
      ByteCopy m t.mem loc ptr n n ∧ ∀ j ∈ [3, 4], t.regs j = r j) := by
  suffices ∀ i ≤ n, ∃ t, CheckedTrace p ⟨push + 176, r, f, m, fs⟩ t ∧
      t.pc = (if i = n then push + 194 else push + 176) ∧ t.fsBase = fs ∧
      ByteCopy m t.mem loc ptr n i ∧ Loop t.regs loc ptr n i ∧
      ∀ j ∈ [3, 4], t.regs j = r j by
    obtain ⟨t, path, pc, tls, copied, -, kept⟩ := this n le_rfl
    exact ⟨by dsimp only; decide, t, path, pc.trans (ite_eq_left rfl), tls, copied, kept⟩
  intro i bound
  induction i with
  | zero =>
    exact ⟨_, .refl, (ite_eq_right (by omega)).symm, rfl, .start, ⟨source, dest, index, length⟩,
      fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨⟨c, g, f', heap, fs'⟩, path, pc, tls, copied, reg, kept⟩ := ih (by omega)
    obtain rfl : c = push + 176 := pc.trans (ite_eq_right (by omega))
    obtain rfl : fs' = fs := tls
    obtain ⟨-, t, step, pc', tls', ⟨v, value, mem⟩, reg', kept'⟩ :=
      copyStep (fs := fs') (f := f') (code.changes copied.changes fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact write) reg (by omega) small read write
    refine ⟨t, path.trans step, pc', tls', ?_, reg', fun j mem => (kept' j mem).trans (kept j mem)⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart v value

/-- The epilogue returns the object. -/
theorem pushLeave (code : Linked p m) (room : StackRoom p 4224 80 0 sp) (top : r 4 = sp)
    (dst : r 3 = obj) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (saved : Slots m sp (pushSaved g guard back))
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨push + 194, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.regs 4 = sp + 80#64 ∧
      (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = obj) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  simp only [Slots, pushSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s8, s24, s32, s40, s48, s56, s64, s72, -⟩ := saved
  x86_steps 1 code ex room [top, s8, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s24, s32, s40, s48, s56, s64, s72,
    calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user,
    trivial, trivial, ?_⟩
  simp [dst]

end BtcLean.Impl.ISA.X86.CheckSig
