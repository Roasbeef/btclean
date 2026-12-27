import BtcLean.Impl.ISA.X86.CoreSha256.InlineCopy
import BtcLean.Impl.ISA.X86.CoreSha256.WriteStage

/-!
  # Core's CSHA256::Write on x86-64

  `Write` fills a started block, compresses the full blocks of the input and
  keeps the rest in the buffer. It calls `memcpy` for the rest and the block
  function for the blocks. The copy that fills a block is inlined.

  Checked claims:
  * `leads_write`: afterwards the object took in the input. The function
    writes only to the object and to 1096 bytes below the return address.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Sha (Taken slice waiting slice_add slice_changes slice_length
  slice_congr chaining_changes buffered_slice)
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {n k w : Nat}

/-- The return of `Write`. -/
private abbrev Wrote (m : Memory) (r : Nat → Word) (f : Flags) (fs : Word) (n : Nat) :
    State → Prop :=
  Returned saved ⟨coreAMD64Sha256WriteBase, r, f, m, fs⟩ [(r 7, 104), (r 4 - 1096#64, 1096)]
    fun q heap => q 0 = r 7 ∧ Taken m heap (r 7) (slice m (r 6) n)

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

/-- The low six bits. -/
theorem masked (x : Word) : x.setWidth 32 &&& 63#32 = BitVec.ofNat 32 (x.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  refine (Nat.and_two_pow_sub_one_eq_mod _ 6).trans ?_
  omega

/-- An input ends below the upper part of the address space. -/
private theorem below {a : Word} (src : Shown (reads p) 1 (a, n)) :
    n = 0 ∨ a.toNat + n ≤ 2 ^ 47 := by
  obtain ⟨fits, all⟩ := src.read
  dsimp only at fits all
  rcases Nat.eq_zero_or_pos n with zero | pos
  · exact .inl zero
  · have last := (all (n - 1) (by omega)).1
    unfold Canonical at last
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at last
    omega

set_option maxRecDepth 65536 in
/-- The end of the function. -/
private theorem closing (prog₀ : Program p fs m) (call : WriteCall p m r n)
    (stage : WriteStage p fs m r n u heap) :
    Leads p lib ⟨coreAMD64Sha256WriteBase + 121#64, u, g, heap, fs⟩ (Wrote m r f fs n) := by
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u4, u5, u15, df', s14, s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have guard := prog₀.guard
  have guardFixed := prog₀.guardFixed
  x_run code
  x_run code
  x_return
  exact ⟨trivial, taken⟩

set_option maxRecDepth 65536 in
/-- The rest of the input goes to the buffer. -/
private theorem keeping (prog₀ : Program p fs m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n) (stage : WriteStage p fs m r k u heap) (le : k ≤ n)
    (u3 : u 3 = r 6 + BitVec.ofNat 64 k) (u13 : u 13 = r 6 + BitVec.ofNat 64 n)
    (u14 : u 14 = BitVec.ofNat 64 w) (wait : waiting heap (r 7) = w) (room : w + (n - k) < 64) :
    Leads p lib ⟨coreAMD64Sha256WriteBase + 116#64, u, g, heap, fs⟩ (Wrote m r f fs n) := by
  have fin {u g heap} := closing (lib := lib) (u := u) (heap := heap) (g := g) (f := f) prog₀ call
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u4, u5, u15, df', s14, s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have fits := below src
  x_run code 121
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  refine leads_branch (fun h => ?_) fun h => ?_
  · have dst : Owned (reads p) (writes p) 1 (r 7 + (BitVec.ofNat 64 w + 32#64), j) := by
      rw [BitVec.add_comm (BitVec.ofNat 64 w)]
      exact ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    have src' : Shown (reads p) 1 (r 6 + BitVec.ofNat 64 k, j) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have low : j < 2 ^ 64 := by omega
    have len : r 6 + BitVec.ofNat 64 (k + j) - (r 6 + BitVec.ofNat 64 k) = BitVec.ofNat 64 j := by
      rw [distance _ le, Nat.add_sub_cancel_left]
    x_run code
    simp only [len]
    x_call leads_copy (n := j) (al := 1) (be := 1) (small := low) cover with
      q heap' moved ⟨result, bytes⟩
    have input : slice heap' (r 7 + 32#64 + word w) j = slice m (r 6 + word k) j := by
      rw [word, BitVec.add_assoc, BitVec.add_comm 32#64]
      exact (slice_congr bytes).trans (slice_changes (qs := [(r 7, 104), (r 4 - 1096#64, 1096)])
        (by region) (by region))
    have rest : Changes [(r 7 + 32#64, 64), (r 4 - 1096#64, 1040)] heap heap' := by region
    have old : slice heap' (r 7 + 32#64) w = slice heap (r 7 + 32#64) w := by
      rcases Nat.eq_zero_or_pos w with rfl | pos
      · rfl
      · refine (slice_changes moved ?_).trans
          (slice_changes (qs := [(r 4 - 1096#64, 1096)]) (by region) (by region))
        rw [BitVec.add_comm (BitVec.ofNat 64 w)]
        region
    clear moved bytes dst src'
    x_run code 121
    refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try x_fact
    rw [slice_add]
    refine taken.trans (.short ?_ ?_ ?_ ?_ ?_)
    · rw [wait, slice_length]
      omega
    · refine chaining_changes (qs := [(r 7 + 32#64, 72), (r 4 - 1096#64, 1040)]) ?_ ?_ <;> region
    · change readLE _ (r 7 + 96#64) 8 = readLE _ (r 7 + 96#64) 8 + _
      simp only [readMemory, slice_length, word]
    · rw [wait]
      refine Eq.trans ?_ old
      refine slice_changes (qs := [(r 7 + 96#64, 8)]) ?_ ?_ <;> region
    · rw [wait, slice_length, ← input, word]
      change slice _ (r 7 + 32#64 + BitVec.ofNat 64 w) j = _
      refine slice_changes (qs := [(r 7 + 96#64, 8)]) ?_ ?_ <;> region
  · obtain rfl : j = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
      omega
    exact fin ⟨prog, u4, u5, u15, df', s14, s13, s12, s5, s3, copy, changes, taken⟩

set_option maxRecDepth 65536 in
/-- The full blocks go to the block function. -/
private theorem blocks (prog₀ : Program p fs m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n) (stage : WriteStage p fs m r k u heap) (le : k ≤ n)
    (u3 : u 3 = r 6 + BitVec.ofNat 64 k) (u13 : u 13 = r 6 + BitVec.ofNat 64 n)
    (u14 : u 14 = BitVec.ofNat 64 w) (wait : waiting heap (r 7) = w)
    (room : w = 0 ∨ w + (n - k) < 64) :
    Leads p lib ⟨coreAMD64Sha256WriteBase + 68#64, u, g, heap, fs⟩ (Wrote m r f fs n) := by
  have fin {k w u g heap} := keeping (u := u) (heap := heap) (g := g) (f := f) (k := k) (w := w)
    prog₀ cover keep call
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u4, u5, u15, df', s14, s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have fits := below src
  have pointer := prog₀.pointer
  have pointerFixed := prog₀.pointerFixed
  have pointerValue := prog₀.pointerValue
  x_run code
  rw [distance _ le, toInt_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · refine fin (k := k) (w := w) ⟨prog, ?_, ?_, ?_, ?_, s14, s13, s12, s5, s3, copy, changes,
      taken⟩ le ?_ ?_ ?_ wait (by omega)
    all_goals x_fact
  · obtain rfl : w = 0 := by omega
    obtain ⟨b, hb⟩ : ∃ b, b = (n - k) / 64 := ⟨_, rfl⟩
    have some : 0 < b := by omega
    have most : 64 * b < 2 ^ 64 := by omega
    have next : k + 64 * b ≤ n := by omega
    have chunk : Shown (reads p) 1 (r 6 + BitVec.ofNat 64 k, 64 * b) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    x_run code
    simp only [quotient (show n - k < 2 ^ 63 by omega), ← hb]
    x_call leads_transform (n := b) prog (some := some) (fits := most) with q heap' changes' state
    rename_i state
    x_run code 116
    simp only [product] at prog ⊢
    have now := taken.trans (out := storeLE 8 heap' (r 7 + 96#64)
      (readLE heap (r 7 + 96#64) 8 + BitVec.ofNat 64 (64 * b)))
      (b := slice m (r 6 + word k) (64 * b)) (.full ?_ ?_ ?_)
    · rw [← slice_add] at now
      refine fin (k := k + 64 * b) (w := 0) ⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        now⟩ next ?_ ?_ ?_ ?_ (by omega)
      all_goals try x_fact
      · rw [BitVec.ofNat_add]
      · rw [now.waits, slice_length]
        have old := taken.waits
        rw [slice_length] at old
        omega
    · rw [wait, slice_length]
      omega
    · rw [buffered_slice, wait]
      refine (chaining_changes (qs := [(r 7 + 96#64, 8)]) (m := heap') ?_ ?_).trans
        (state.trans ?_)
      · region
      · region
      · exact congrArg₂ Core.Sha.rounds
          (chaining_changes (qs := [(r 4 - 1096#64, 1096)]) (by region) (by region))
          (slice_changes (qs := [(r 7, 104), (r 4 - 1096#64, 1096)]) (by region) (by region))
    · change readLE _ (r 7 + 96#64) 8 = readLE _ (r 7 + 96#64) 8 + _
      simp only [readMemory, slice_length, word]

/-- The object after a started block is filled and compressed. -/
private theorem completed {first heap' : Memory} {a : Word} {b : Word} (call : WriteCall p m r n)
    (hw : waiting m (r 7) = w) (hk : w + k = 64) (big : k ≤ n)
    (least : w < 64) (started : 0 < w)
    (frame : Changes [(r 4 - 1096#64, 1096)] m first)
    (moved : Changes [(r 7 + (32#64 + BitVec.ofNat 64 w), k)] first heap)
    (bytes : Copy first heap (r 7 + (32#64 + BitVec.ofNat 64 w)) (r 6) k)
    (value : a = readLE m (r 7 + 96#64) 8 + 64#64 - BitVec.ofNat 64 w)
    (changes : Changes [(r 4 + 18446744073709551352#64, 200), (r 7, 32)]
      (storeLE 8 (storeLE 8 heap (r 7 + 96#64) a) (r 4 + 18446744073709551552#64) b) heap')
    (state : Core.Sha.chaining heap' (r 7) = Core.Sha.rounds
      (Core.Sha.chaining (storeLE 8 (storeLE 8 heap (r 7 + 96#64) a)
        (r 4 + 18446744073709551552#64) b) (r 7))
      (slice (storeLE 8 (storeLE 8 heap (r 7 + 96#64) a) (r 4 + 18446744073709551552#64) b)
        (r 7 + 32#64) (64 * 1))) : Taken m heap' (r 7) (slice m (r 6) k) := by
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  have fits := below src
  have some : 0 < k := by omega
  have dst : Owned (reads p) (writes p) 1 (r 7 + (32#64 + BitVec.ofNat 64 w), k) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  have src' : Shown (reads p) 1 (r 6, k) := ⟨Nat.mod_one _, by dsimp only; region⟩
  have words := chaining_changes (qs := [(r 7 + 32#64, 72), (r 4 - 1096#64, 1096)]) (m := m)
    (heap := storeLE 8 (storeLE 8 heap (r 7 + 96#64) a) (r 4 + 18446744073709551552#64) b)
    (ctx := r 7) (by region) (by region)
  have input : slice (storeLE 8 (storeLE 8 heap (r 7 + 96#64) a) (r 4 + 18446744073709551552#64) b)
      (r 7 + 32#64) (64 * 1) = Core.Sha.bufferedBytes m (r 7) ++ slice m (r 6) k := by
    rw [show 64 * 1 = w + k by omega, slice_add, buffered_slice, hw]
    congr 1
    · refine slice_changes (qs := [(r 7 + (32#64 + BitVec.ofNat 64 w), k), (r 7 + 96#64, 8),
        (r 4 - 1096#64, 1096)]) ?_ ?_ <;> region
    · rw [word, BitVec.add_assoc]
      refine (slice_changes (qs := [(r 7 + 96#64, 8), (r 4 - 1096#64, 1096)]) (m := heap)
        ?_ ?_).trans ((slice_congr bytes).trans
          (slice_changes (qs := [(r 4 - 1096#64, 1096)]) ?_ ?_)) <;> region
  rw [words, input] at state
  refine .full ?_ state ?_
  · rw [hw, slice_length, hk]
  · have room : 64#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 k := by bv_omega
    change readLE _ (r 7 + 96#64) 8 = readLE _ (r 7 + 96#64) 8 + _
    simp only [readMemory, slice_length, word]
    rw [value, ← room, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000 in -- three long runs with symbolic sizes
/-- A started block is filled and compressed. -/
private theorem filling (prog₀ : Program p fs m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n) (stage : WriteStage p fs m r 0 u heap)
    (frame : Changes [(r 4 - 1096#64, 1096)] m heap) (u3 : u 3 = r 6)
    (u7 : u 7 = r 7) (u13 : u 13 = r 6 + BitVec.ofNat 64 n)
    (u14 : u 14 = BitVec.ofNat 64 w) (hw : waiting m (r 7) = w) (least : w < 64)
    (started : 0 < w) (more : 64 ≤ w + n) :
    Leads p lib ⟨coreAMD64Sha256WriteBase + 192#64, u, g, heap, fs⟩ (Wrote m r f fs n) := by
  have rest {k w u g heap} := blocks (u := u) (heap := heap) (k := k) (w := w) (g := g) (f := f)
    prog₀ cover keep call
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := id call
  obtain ⟨prog, u4, u5, u15, df', s14, s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have fits := below src
  have pointer := prog₀.pointer
  have pointerFixed := prog₀.pointerFixed
  have pointerValue := prog₀.pointerValue
  obtain ⟨k, hk⟩ : ∃ k, w + k = 64 := ⟨64 - w, by omega⟩
  have some : 0 < k := by omega
  have big : k ≤ n := by bv_omega
  have small : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    omega
  have wide : (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 k := by bv_omega
  have room : 64#64 - BitVec.ofNat 64 w = (BitVec.ofNat 32 k).setWidth 64 := by bv_omega
  x_run code 208
  simp only [room]
  have dst : Owned (reads p) (writes p) 1 (r 7 + (32#64 + BitVec.ofNat 64 w), k) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  have src' : Shown (reads p) 1 (r 6, k) := ⟨Nat.mod_one _, by dsimp only; region⟩
  refine leads_copy_block (x := BitVec.ofNat 32 k) ‹_› ?_ ?_ ?_
  · x_fact
  · constructor <;> simp only [↓readPut, small]
    · exact some
    · omega
    · exact src'
    · exact dst
    · region
    · region
    · region
  intro q g heap prog' kept df' q0 part
  simp only [↓readPut, readMemory, small] at q0 part
  have moved := part.changes
  have bytes : Copy _ _ _ _ k := part.whole fun _ _ => trivial
  have code := prog'.methods .write
  x_run code
  simp only [wide]
  have block : Shown (reads p) 1 (r 7 + 32#64, 64 * 1) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  x_call leads_transform (n := 1) ‹_› with q' heap' changes' state
  rename_i state
  have before := completed call hw hk big least started frame moved bytes rfl
    changes' state
  x_run code 68
  refine rest (k := k) (w := 0) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, before⟩ big
    ?_ ?_ ?_ ?_ (.inl rfl)
  all_goals try x_fact
  rw [before.waits, hw, slice_length, hk]

set_option maxRecDepth 65536 in
private theorem takes (prog : Program p fs m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n) :
    Leads p lib ⟨coreAMD64Sha256WriteBase, r, f, m, fs⟩ (Wrote m r f fs n) := by
  have rest {k w u g heap} := blocks (u := u) (heap := heap) (k := k) (w := w) (g := g) (f := f)
    prog cover keep call
  have fill {w u g heap} := filling (u := u) (heap := heap) (w := w) (g := g) (f := f) prog cover
    keep call
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  have code := prog.methods .write
  have fits := below src
  obtain ⟨guard, guardFixed, pointer, pointerFixed, pointerValue⟩ :=
    (⟨prog.guard, prog.guardFixed, prog.pointer, prog.pointerFixed, prog.pointerValue⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _)
  have least : waiting m (r 7) < 64 := Nat.mod_lt _ (by decide)
  have same {heap : Memory} (c : Changes [(r 4 - 1096#64, 1096)] m heap) :
      Taken m heap (r 7) (slice m (r 6) 0) := (Taken.none m (r 7)).elsewhere c (by region)
  x_run code
  simp only [masked]
  change waiting m (r 7) < 64 at least
  generalize hw : (readLE m (r 7 + 96#64) 8).toNat % 64 = w
  replace hw : waiting m (r 7) = w := hw
  rw [hw] at least
  have low : BitVec.setWidth 64 (BitVec.ofNat 32 w) = BitVec.ofNat 64 w := by bv_omega
  simp only [low]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have h : w = 0 := by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    refine rest (k := 0) (w := w) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      same ?_⟩ (Nat.zero_le n) ?_ ?_ ?_ ?_ (.inl h)
    all_goals try x_fact
    rw [← hw]
    simp only [waiting, readMemory]
  · have started : 0 < w := Nat.pos_of_ne_zero fun none => h (by rw [none])
    x_run code
    refine leads_branch (fun h => ?_) fun h => ?_
    · refine fill
        ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, same ?_⟩ ?_ ?_ ?_ ?_ ?_ hw least
        started (by bv_omega)
      all_goals x_fact
    · refine rest (k := 0) (w := w) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        same ?_⟩ (Nat.zero_le n) ?_ ?_ ?_ ?_ (.inr (by bv_omega))
      all_goals try x_fact
      rw [← hw]
      simp only [waiting, readMemory]

/-- `Write` takes in the bytes at RSI. -/
theorem leads_write (prog : Program p fs m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 1096#64, 1096)) (top : Shown (reads p) 8 (r 4, 8))
    (ctx : Owned (reads p) (writes p) 1 (r 7, 104)) (src : Shown (reads p) 1 (r 6, n))
    (size : r 2 = BitVec.ofNat 64 n) (one : Apart (r 4 - 1096#64, 1104) (r 7, 104))
    (two : Apart (r 4 - 1096#64, 1104) (r 6, n)) (gap : Apart (r 7, 104) (r 6, n)) :
    Leads p lib ⟨coreAMD64Sha256WriteBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64Sha256WriteBase, r, f, m, fs⟩
        [(r 7, 104), (r 4 - 1096#64, 1096)] fun q heap =>
          q 0 = r 7 ∧ Taken m heap (r 7) (slice m (r 6) n)) :=
  takes prog cover keep ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩

end BtcLean.Impl.ISA.X86.CoreSha256
