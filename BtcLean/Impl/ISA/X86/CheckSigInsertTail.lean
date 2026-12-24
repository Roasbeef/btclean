import BtcLean.Impl.ISA.X86.CheckSigInsertEnter

/-!
  # Storing one more script byte on x86-64

  Once the object has room, prevector::insert shifts the bytes behind the
  position. At the end of a script there are none. It then counts the new
  byte and stores it.

  Checked claims:
  * After a growth call the insertion continues in the new block.
  * The shift asks memmove for zero bytes.
  * The length grows by one and the byte lands behind the script.
  * The epilogue restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs obj data back guard src loc : Word} {n c : Nat}

/-- The grown object always has a block. -/
theorem insertRejoin (code : Linked p m) (dst : r 5 = obj) (place : r 13 = word n)
    (access : UserSpan p.readable obj 32) (block : ScriptBlock m obj data c n) :
    CheckedArrives p ⟨insert + 171, r, f, m, fs⟩ (fun t => t.pc = insert + 59 ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 13 = data + word n ∧ t.regs 2 = word n ∧
      ∀ j ∈ [4, 3, 5, 14, 15], t.regs j = r j) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨field, ptr, -, fits, small⟩ := block
  have low := Counts.low (n := n + 29) (by omega)
  have low3 := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n + 29) (by omega)
  have less2 : word (n + 29) + 18446744073709551587#64 = word n := by
    rw [← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have big : decide (n + 29 ≤ 28) = false := by simp
  have direct := Counts.inline (n := n + 29) (by omega)
  have a0 : UserSpan p.readable obj 8 := access.head 8 (by decide)
  have a28 : UserSpan p.readable (obj + 28#64) 4 := access.at_ 28 4 (by decide)
  x86_block code 59
  x86_norm [dst, field, low, value, direct, big, ↓reduceIte, Bool.false_eq_true, Counts.low28]
  refine ⟨a28, ?_⟩
  x86_block code 59
  x86_norm [dst, ptr]
  refine ⟨a0, ?_⟩
  x86_block code 59
  x86_norm [place, less2, low3]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, BitVec.add_comm _ _, rfl,
    by simp [put_apply, dst]⟩

/-- The shift moves nothing. -/
theorem insertShift (code : Linked p m) (room : StackRoom p 4160 64 0 sp) (top : r 4 = sp)
    (index : r 3 = word n) (length : r 2 = word n) :
    CheckedArrives p ⟨insert + 59, r, f, m, fs⟩ (fun t =>
      Calling sp fs t.regs m (HeapService.move).base (insert + 73) t ∧ t.regs 2 = 0 ∧
      ∀ j ∈ [3, 5, 13, 14, 15], t.regs j = r j) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  x86_walk code ex room [top, index, length, BitVec.sub_self, BitVec.add_right_neg]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_,
    fun _ _ => rfl⟩, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · rfl
  · simp [put_apply]

/-- The length and the byte are stored. -/
theorem insertStore (code : Linked p m) (dst : r 5 = obj) (from_ : r 14 = src)
    (place : r 13 = loc) (write : UserSpan p.writable obj 32)
    (read : UserSpan p.readable obj 32) (byte : UserSpan p.readable src 1)
    (new : UserSpan p.writable loc 1) (field : readLE m (obj + 28#64) 4 = word n)
    (small : n + 1 < 2 ^ 32) :
    CheckedArrives p ⟨insert + 73, r, f, m, fs⟩ (fun t => t.pc = insert + 85 ∧ t.fsBase = fs ∧
      (∀ j ∈ [4, 15], t.regs j = r j) ∧ ∃ v : Word,
      v.truncate 8 = storeLE 4 m (obj + 28#64) (word (n + 1)) src ∧
      t.mem = storeLE 1 (storeLE 4 m (obj + 28#64) (word (n + 1))) loc v) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have low1 := Counts.low (n := n + 1) (by omega)
  have next : word n + 1#64 = word (n + 1) := Counts.add n 1
  x86_block code 85
  x86_norm [dst, field, low, low1, next]
  refine ⟨⟨read.at_ 28 4 (by decide), write.at_ 28 4 (by decide)⟩, ?_⟩
  replace code := code.afterStore 4 (word (n + 1))
    ((write.at_ 28#64 4 (by decide)).apart ex)
  x86_block code 85
  x86_norm [from_, place]
  refine ⟨byte, store_next code ex new fun code => ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply], _, by
    simp [Btcd.RiscV.readByte], rfl⟩

/-- The epilogue returns with the caller's registers. -/
theorem insertLeave (code : Linked p m) (room : StackRoom p 4160 64 0 sp) (top : r 4 = sp)
    (rest : r 15 = g 15) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (saved : Slots m sp (insertSaved g guard back))
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨insert + 85, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.regs 4 = sp + 64#64 ∧
      (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧ t.mem = m) := by
  have ex := (code .insert).2
  replace code := (code .insert).1
  simp only [Code.base, Code.image] at code ex
  simp only [Slots, insertSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s8, s16, s24, s32, s40, s48, s56, -⟩ := saved
  x86_steps 1 code ex room [top, s8, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s16, s24, s32, s40,
    s48, s56, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp [rest]

end BtcLean.Impl.ISA.X86.CheckSig
