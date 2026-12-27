import BtcLean.Impl.ISA.RV64.CoreSha256.WriteStage

/-!
  # Core's CSHA256::Write on RV64

  `Write` fills a started block, compresses the full blocks of the input and
  keeps the rest in the buffer. It calls `memcpy` for the bytes in the buffer
  and the block function for the blocks.

  Checked claims:
  * `leads_write`: afterwards the object took in the input. The function
    writes only to the object and to 1104 bytes below the stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Sha (Taken slice waiting slice_add slice_changes slice_length
  slice_congr chaining_changes buffered_slice)
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {n k f : Nat}

/-- The return of `Write`. -/
private abbrev Wrote (m : Memory) (r : Nat → Word) (n : Nat) : State → Prop :=
  Returned ⟨coreRV64Sha256WriteBase, r, m⟩ [(r 10, 104), (r 2 - 1104#64, 1104)] fun q heap =>
    q 10 = r 10 ∧ Taken m heap (r 10) (slice m (r 11) n)

/-- The low six bits. -/
theorem masked (x : Word) : x &&& 63#64 = BitVec.ofNat 64 (x.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 6).trans (Nat.mod_eq_of_lt (by omega)).symm

private theorem distance (x : Word) (le : k ≤ n) :
    x + BitVec.ofNat 64 n - (x + BitVec.ofNat 64 k) = BitVec.ofNat 64 (n - k) := by
  bv_omega

private theorem quotient (small : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).sshiftRight 6 = BitVec.ofNat 64 (n / 64) := by
  have positive : (BitVec.ofNat 64 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, toNat_small (by omega)]
    omega
  rw [BitVec.sshiftRight_eq_of_msb_false positive]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_small (by omega), toNat_small (by omega),
    Nat.shiftRight_eq_div_pow]

private theorem product (n : Nat) : BitVec.ofNat 64 n <<< 6 = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- An input ends below the upper part of the address space. -/
private theorem below (prog : Program p cell m) {a : Word} (src : Shown p.readable 1 (a, n)) :
    n = 0 ∨ a.toNat + n ≤ 2 ^ 56 := by
  obtain ⟨fits, all⟩ := src.read
  dsimp only at fits all
  rcases Nat.eq_zero_or_pos n with zero | pos
  · exact .inl zero
  · have last := prog.low _ (all (n - 1) (by omega))
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at last
    omega

set_option maxRecDepth 65536 in
/-- The end of the function. -/
private theorem closing (prog₀ : Program p cell m) (call : WriteCall p r n)
    (stage : WriteStage p cell m r n u heap) :
    Leads p lib ⟨coreRV64Sha256WriteBase + 116#64, u, heap⟩ (Wrote m r n) := by
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u2, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes, taken⟩ :=
    stage
  have code := prog.methods .write
  have guard := prog₀.guard
  have guardFixed := prog₀.guardFixed
  rv_run code
  rv_run code
  rv_return
  exact ⟨trivial, taken⟩

set_option maxRecDepth 65536 in
/-- The rest of the input goes to the buffer. -/
private theorem keeping (prog₀ : Program p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : WriteCall p r n)
    (stage : WriteStage p cell m r k u heap) (le : k ≤ n) (u8 : u 8 = r 11 + BitVec.ofNat 64 k)
    (u18 : u 18 = BitVec.ofNat 64 f) (u19 : u 19 = r 11 + BitVec.ofNat 64 n)
    (wait : waiting heap (r 10) = f) (room : f + (n - k) < 64) :
    Leads p lib ⟨coreRV64Sha256WriteBase + 112#64, u, heap⟩ (Wrote m r n) := by
  have fin {u heap} := closing (lib := lib) (u := u) (heap := heap) prog₀ call
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u2, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes, taken⟩ :=
    stage
  have code := prog.methods .write
  have fits := below prog₀ src
  rv_run code
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  refine leads_branch (fun h => ?_) fun h => ?_
  · have dst : Owned p.readable p.writable 1 (r 10 + (32#64 + BitVec.ofNat 64 f), j) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    have src' : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, j) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have low : j < 2 ^ 64 := by omega
    have len : r 11 + BitVec.ofNat 64 (k + j) - (r 11 + BitVec.ofNat 64 k) = BitVec.ofNat 64 j := by
      rw [distance _ le, Nat.add_sub_cancel_left]
    rv_run code
    simp only [len]
    rv_call leads_copy (n := j) (al := 1) (be := 1) (small := low) cover with
      q heap' moved ⟨result, bytes⟩
    have input : slice heap' (r 10 + 32#64 + word f) j = slice m (r 11 + word k) j := by
      rw [word, BitVec.add_assoc]
      exact (slice_congr bytes).trans (slice_changes changes (by region))
    have rest : Changes [(r 10 + 32#64, 64), (r 2 - 1104#64, 1024)] heap heap' := by region
    have old : slice heap' (r 10 + 32#64) f = slice heap (r 10 + 32#64) f := by
      rcases Nat.eq_zero_or_pos f with rfl | pos
      · rfl
      · exact slice_changes moved (by region)
    clear moved bytes dst src'
    rv_run code 116
    refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rv_fact
    rw [slice_add]
    refine taken.trans (.short ?_ ?_ ?_ ?_ ?_)
    · rw [wait, slice_length]
      omega
    · refine chaining_changes (qs := [(r 10 + 32#64, 72), (r 2 - 1104#64, 1024)]) ?_ ?_ <;> region
    · change readLE _ (r 10 + 96#64) 8 = readLE _ (r 10 + 96#64) 8 + _
      simp only [readMemory, slice_length, word]
    · rw [wait]
      refine Eq.trans ?_ old
      refine slice_changes (qs := [(r 10 + 96#64, 8)]) ?_ ?_ <;> region
    · rw [wait, slice_length, ← input, word]
      change slice _ (r 10 + 32#64 + BitVec.ofNat 64 f) j = _
      refine slice_changes (qs := [(r 10 + 96#64, 8)]) ?_ ?_ <;> region
  · obtain rfl : j = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
      omega
    exact fin ⟨prog, u2, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes, taken⟩

set_option maxRecDepth 65536 in
/-- The full blocks go to the block function. -/
private theorem blocks (prog₀ : Program p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : WriteCall p r n)
    (stage : WriteStage p cell m r k u heap) (le : k ≤ n) (u8 : u 8 = r 11 + BitVec.ofNat 64 k)
    (u18 : u 18 = BitVec.ofNat 64 f) (u19 : u 19 = r 11 + BitVec.ofNat 64 n)
    (wait : waiting heap (r 10) = f) (room : f = 0 ∨ f + (n - k) < 64) :
    Leads p lib ⟨coreRV64Sha256WriteBase + 64#64, u, heap⟩ (Wrote m r n) := by
  have fin {k f u heap} := keeping (u := u) (heap := heap) (k := k) (f := f) prog₀ cover keep call
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u2, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes, taken⟩ :=
    stage
  have code := prog.methods .write
  have fits := below prog₀ src
  have pointer := prog₀.pointer
  have pointerFixed := prog₀.pointerFixed
  have pointerValue := prog₀.pointerValue
  rv_run code
  rw [distance _ le, toInt_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · refine fin (k := k) (f := f) ⟨prog, ?_, ?_, ?_, ?_, s1, s8, s9, s18, s19, s20, s21, s22, copy,
      changes, taken⟩ le ?_ ?_ ?_ wait (by omega)
    all_goals rv_fact
  · obtain rfl : f = 0 := by omega
    obtain ⟨b, hb⟩ : ∃ b, b = (n - k) / 64 := ⟨_, rfl⟩
    have some : 0 < b := by omega
    have most : 64 * b < 2 ^ 64 := by omega
    have next : k + 64 * b ≤ n := by omega
    have chunk : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, 64 * b) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    rv_run code
    simp only [quotient (show n - k < 2 ^ 63 by omega), ← hb]
    rv_call leads_transform (n := b) prog cover (some := some) (fits := most) with
      q heap' changes' state
    rename_i state
    rv_run code 112
    simp only [product] at prog ⊢
    have now := taken.trans (out := Btcd.RiscV.storeLE 8 heap' (r 10 + 96#64)
      (readLE heap (r 10 + 96#64) 8 + BitVec.ofNat 64 (64 * b)))
      (b := slice m (r 11 + word k) (64 * b)) (.full ?_ ?_ ?_)
    · rw [← slice_add] at now
      refine fin (k := k + 64 * b) (f := 0) ⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, now⟩ next ?_ ?_ ?_ ?_ (by omega)
      all_goals try rv_fact
      · rw [BitVec.ofNat_add]
      · rw [now.waits, slice_length]
        have old := taken.waits
        rw [slice_length] at old
        omega
    · rw [wait, slice_length]
      omega
    · rw [buffered_slice, wait]
      refine (chaining_changes (qs := [(r 10 + 96#64, 8)]) (m := heap') ?_ ?_).trans
        (state.trans ?_)
      · region
      · region
      · rw [slice_changes changes (by region)]
        rfl
    · change readLE _ (r 10 + 96#64) 8 = readLE _ (r 10 + 96#64) 8 + _
      simp only [readMemory, slice_length, word]

set_option maxRecDepth 65536 in
private theorem takes (prog : Program p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : WriteCall p r n) :
    Leads p lib ⟨coreRV64Sha256WriteBase, r, m⟩
      (Returned ⟨coreRV64Sha256WriteBase, r, m⟩ [(r 10, 104), (r 2 - 1104#64, 1104)] fun q heap =>
        q 10 = r 10 ∧ Taken m heap (r 10) (slice m (r 11) n)) := by
  have rest {k f u heap} := blocks (u := u) (heap := heap) (k := k) (f := f) prog cover keep call
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  have code := prog.methods .write
  have fits := below prog src
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.slot, prog.slotFixed, prog.slotValue, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  have pointer := prog.pointer
  have pointerFixed := prog.pointerFixed
  have pointerValue := prog.pointerValue
  have least : waiting m (r 10) < 64 := Nat.mod_lt _ (by decide)
  have same {heap : Memory} (c : Changes [(r 2 - 1104#64, 1104)] m heap) :
      Taken m heap (r 10) (slice m (r 11) 0) := (Taken.none m (r 10)).elsewhere c (by region)
  rv_run code
  rw [masked]
  change waiting m (r 10) < 64 at least
  generalize hf : (readLE m (r 10 + 96#64) 8).toNat % 64 = f
  replace hf : waiting m (r 10) = f := hf
  rw [hf] at least
  refine leads_branch (fun h => ?_) fun h => ?_
  · refine rest (k := 0) (f := f) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      same ?_⟩ (Nat.zero_le n) ?_ ?_ ?_ ?_ (.inl (by bv_omega))
    all_goals try rv_fact
    rw [← hf]
    simp only [waiting, readMemory]
  rv_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain ⟨k, hk⟩ : ∃ k, f + k = 64 := ⟨64 - f, by omega⟩
    have big : k ≤ n := by bv_omega
    have room : 64#64 - BitVec.ofNat 64 f = BitVec.ofNat 64 k := by bv_omega
    rv_run code
    simp only [room]
    have dst : Owned p.readable p.writable 1 (r 10 + (32#64 + BitVec.ofNat 64 f), k) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    have src' : Shown p.readable 1 (r 11, k) := ⟨Nat.mod_one _, by dsimp only; region⟩
    have low : k < 2 ^ 64 := by omega
    rv_call leads_copy (n := k) (al := 1) (be := 1) (small := low) cover with
      q heap changes ⟨result, bytes⟩
    rv_run code
    have block : Shown p.readable 1 (r 10 + 32#64, 64 * 1) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    rv_call leads_transform (n := 1) ‹_› cover with q' heap' changes' state
    rename_i state
    have before : Taken m heap' (r 10) (slice m (r 11) k) := by
      have words := state.trans (congrArg₂ Core.Sha.rounds
        (chaining_changes (qs := [(r 10 + 32#64, 72), (r 2 - 1104#64, 1104)]) (m := m)
          (by region) (by region)) rfl)
      have input : slice (Btcd.RiscV.storeLE 8 heap (r 10 + 96#64)
          (readLE m (r 10 + 96#64) 8 + 64#64 - BitVec.ofNat 64 f)) (r 10 + 32#64) (64 * 1) =
          Core.Sha.bufferedBytes m (r 10) ++ slice m (r 11) k := by
        rw [show 64 * 1 = f + k by omega, slice_add, buffered_slice, hf]
        congr 1
        · refine slice_changes (qs := [(r 10 + (32#64 + BitVec.ofNat 64 f), k), (r 10 + 96#64, 8),
            (r 2 - 1104#64, 1104)]) ?_ ?_ <;> region
        · rw [word, BitVec.add_assoc]
          refine (slice_changes (qs := [(r 10 + 96#64, 8)]) (m := heap) ?_ ?_).trans
            ((slice_congr bytes).trans
              (slice_changes (qs := [(r 2 - 1104#64, 1104)]) ?_ ?_)) <;> region
      refine .full ?_ (words.trans (congrArg _ input)) ?_
      · rw [hf, slice_length, hk]
      · change readLE _ (r 10 + 96#64) 8 = readLE _ (r 10 + 96#64) 8 + _
        simp only [readMemory, slice_length, word]
        rw [← room, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rv_run code 64
    refine rest (k := k) (f := 0) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      before⟩ big ?_ ?_ ?_ ?_ (.inl rfl)
    all_goals try rv_fact
    rw [before.waits, hf, slice_length, hk]
  · refine rest (k := 0) (f := f) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      same ?_⟩ (Nat.zero_le n) ?_ ?_ ?_ ?_ (.inr (by bv_omega))
    all_goals try rv_fact
    rw [← hf]
    simp only [waiting, readMemory]

/-- `Write` takes in the bytes at A1. -/
theorem leads_write (prog : Program p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 1104#64, 1104))
    (ctx : Owned p.readable p.writable 8 (r 10, 104)) (src : Shown p.readable 1 (r 11, n))
    (size : r 12 = BitVec.ofNat 64 n) (one : Apart (r 2 - 1104#64, 1104) (r 10, 104))
    (two : Apart (r 2 - 1104#64, 1104) (r 11, n)) (gap : Apart (r 10, 104) (r 11, n)) :
    Leads p lib ⟨coreRV64Sha256WriteBase, r, m⟩
      (Returned ⟨coreRV64Sha256WriteBase, r, m⟩ [(r 10, 104), (r 2 - 1104#64, 1104)] fun q heap =>
        q 10 = r 10 ∧ Taken m heap (r 10) (slice m (r 11) n)) :=
  takes prog cover keep ⟨link, stack, ctx, src, size, one, two, gap⟩

end BtcLean.Impl.ISA.RV64.CoreSha256
