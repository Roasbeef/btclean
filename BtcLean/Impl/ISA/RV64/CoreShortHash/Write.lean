import BtcLean.Impl.ISA.RV64.CoreSha256.Write
import BtcLean.Impl.ISA.RV64.CoreShortHash.WriteStage

/-!
  # Write of Core's SHA-1 and RIPEMD-160 on RV64

  `Write` fills a started block, compresses the full blocks of the input and
  keeps the rest in the buffer. It calls `memcpy` for the bytes in the buffer
  and the block function for each block. Both classes have the same
  instructions at different addresses.

  Checked claims:
  * `leads_write`: afterwards the object took in the input. The function
    writes only to the object and to 1104 bytes below the stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (Taken waiting buffered chaining chaining_changes)
open BtcLean.Impl.ISA.Core.Sha (slice slice_add slice_changes slice_length slice_congr)
open CoreSha256 (helpers leads_copy masked)
open Wide

variable {h : ShortHash} {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory}
  {r u : Nat → Word} {n k f : Nat}

/-- The return of `Write`. -/
private abbrev Wrote (h : ShortHash) (m : Memory) (r : Nat → Word) (n : Nat) : State → Prop :=
  Returned ⟨Service.write.base h, r, m⟩ [(r 10, 96), (r 2 - 1104#64, 1104)] fun q heap =>
    q 10 = r 10 ∧ Taken h m heap (r 10) (slice m (r 11) n)

private theorem distance (x : Word) (le : k ≤ n) :
    x + BitVec.ofNat 64 n - (x + BitVec.ofNat 64 k) = BitVec.ofNat 64 (n - k) := by
  bv_omega

/-- An input ends below the upper part of the address space. -/
private theorem below (prog : Program h p cell m) {a : Word} (src : Shown p.readable 1 (a, n)) :
    n = 0 ∨ a.toNat + n ≤ 2 ^ 56 := by
  obtain ⟨fits, all⟩ := src.read
  dsimp only at fits all
  rcases Nat.eq_zero_or_pos n with zero | pos
  · exact .inl zero
  · have last := prog.common.low _ (all (n - 1) (by omega))
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at last
    omega

set_option maxRecDepth 65536 in
/-- The end of the function. -/
private theorem closing (prog₀ : Program h p cell m) (call : WriteCall p r n)
    (stage : WriteStage h p cell m r n n u heap) :
    Leads p lib ⟨Service.write.base h + 110#64, u, heap⟩ (Wrote h m r n) := by
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u2, u9, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes,
    taken⟩ := stage
  have code := prog.methods .write
  have guard := prog₀.common.guard
  have guardFixed := prog₀.common.guardFixed
  cases h <;>
  · simp only [Wrote, image, Service.base, Service.code] at code ⊢
    rv_run code
    rv_run code
    rv_return
    exact ⟨trivial, taken⟩

set_option maxRecDepth 65536 in
/-- The rest of the input goes to the buffer. -/
private theorem keeping (prog₀ : Program h p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : WriteCall p r n)
    (stage : WriteStage h p cell m r n k u heap) (le : k ≤ n) (u8 : u 8 = r 11 + BitVec.ofNat 64 k)
    (u18 : u 18 = BitVec.ofNat 64 (n - k)) (u22 : u 22 = BitVec.ofNat 64 f)
    (wait : waiting heap (r 10) = f) (room : f + (n - k) < 64) :
    Leads p lib ⟨Service.write.base h + 106#64, u, heap⟩ (Wrote h m r n) := by
  have fin {u heap} := closing (lib := lib) (u := u) (heap := heap) prog₀ call
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u2, u9, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes,
    taken⟩ := stage
  have code := prog.methods .write
  have fits := below prog₀ src
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left] at u18 room
  cases h <;>
  · simp only [Wrote, image, Service.base, Service.code] at code fin ⊢
    rv_run code
    refine leads_branch (fun h => ?_) fun h => ?_
    · have dst : Owned p.readable p.writable 1 (r 10 + (20#64 + BitVec.ofNat 64 f), j) :=
        ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
      have src' : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, j) :=
        ⟨Nat.mod_one _, by dsimp only; region⟩
      have low : j < 2 ^ 64 := by omega
      rv_run code
      rv_call leads_copy (n := j) (al := 1) (be := 1) (small := low) cover with
        q heap' moved ⟨result, bytes⟩
      have input : slice heap' (r 10 + 20#64 + word f) j = slice m (r 11 + word k) j := by
        rw [word, BitVec.add_assoc]
        exact (slice_congr bytes).trans (slice_changes changes (by region))
      have rest : Changes [(r 10 + 20#64, 64), (r 2 - 1104#64, 1024)] heap heap' := by region
      have old : slice heap' (r 10 + 20#64) f = slice heap (r 10 + 20#64) f := by
        rcases Nat.eq_zero_or_pos f with rfl | pos
        · rfl
        · exact slice_changes moved (by region)
      clear moved bytes dst src'
      rv_run code 110
      refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try rv_fact
      rw [slice_add]
      refine taken.trans (.short ?_ ?_ ?_ ?_ ?_)
      · rw [wait, slice_length]
        omega
      · refine chaining_changes (qs := [(r 10 + 20#64, 76), (r 2 - 1104#64, 1024)]) ?_ ?_ <;> region
      · simp only [readMemory, slice_length, word]
      · rw [wait]
        refine Eq.trans ?_ old
        refine slice_changes (qs := [(r 10 + 88#64, 8)]) ?_ ?_ <;> region
      · rw [wait, slice_length, ← input, word]
        change slice _ (r 10 + 20#64 + BitVec.ofNat 64 f) j = _
        refine slice_changes (qs := [(r 10 + 88#64, 8)]) ?_ ?_ <;> region
    · obtain rfl : j = 0 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
        omega
      exact fin ⟨prog, u2, u9, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes,
        taken⟩

set_option maxRecDepth 65536 in
/-- One turn of the loop over the full blocks. -/
private theorem turn (prog₀ : Program h p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : WriteCall p r n)
    (stage : WriteStage h p cell m r n k u heap) (le : k + 64 ≤ n)
    (u8 : u 8 = r 11 + BitVec.ofNat 64 k) (u19 : u 19 = 63#64) (u22 : u 22 = 0#64)
    (wait : waiting heap (r 10) = 0)
    (more : ∀ {u heap}, WriteStage h p cell m r n (k + 64) u heap → k + 64 + 64 ≤ n →
      u 8 = r 11 + BitVec.ofNat 64 (k + 64) → u 19 = 63#64 → u 22 = 0#64 →
      waiting heap (r 10) = 0 →
      Leads p lib ⟨Service.write.base h + 78#64, u, heap⟩ (Wrote h m r n)) :
    Leads p lib ⟨Service.write.base h + 78#64, u, heap⟩ (Wrote h m r n) := by
  have fin {k f u heap} := keeping (u := u) (heap := heap) (k := k) (f := f) prog₀ cover keep call
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u2, u9, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes,
    taken⟩ := stage
  have code := prog.methods .write
  have fits := below prog₀ src
  have chunk : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, 64) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have left : r 11 + BitVec.ofNat 64 n - (r 11 + (BitVec.ofNat 64 k + 64#64)) =
      BitVec.ofNat 64 (n - (k + 64)) := by bv_omega
  cases h <;>
  · simp only [Wrote, image, Service.base, Service.code] at code fin more ⊢
    rv_run code
    rv_call leads_block _ prog cover with q heap' changes' state
    rename_i state
    rv_run code 106 78
    simp only [left]
    have now := taken.trans (out := Btcd.RiscV.storeLE 8 heap' (r 10 + 88#64)
      (readLE heap (r 10 + 88#64) 8 + 64#64)) (b := slice m (r 11 + word k) 64) (.full ?_ ?_ ?_)
    · rw [← slice_add] at now
      have zero : waiting (Btcd.RiscV.storeLE 8 heap' (r 10 + 88#64)
          (readLE heap (r 10 + 88#64) 8 + 64#64)) (r 10) = 0 := by
        rw [now.waits, slice_length]
        have old := taken.waits
        rw [slice_length] at old
        omega
      rw [toInt_small (by omega)]
      refine leads_branch (fun h => ?_) fun h => ?_
      · refine more ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, now⟩
          (by omega) ?_ ?_ ?_ zero
        all_goals try rv_fact
        rw [BitVec.ofNat_add]
      · refine fin (k := k + 64) (f := 0) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, now⟩ le ?_ ?_ ?_ zero (by omega)
        all_goals try rv_fact
        rw [BitVec.ofNat_add]
    · rw [wait, slice_length]
    · rw [buffered, wait]
      refine (chaining_changes (qs := [(r 10 + 88#64, 8)]) (m := heap') ?_ ?_).trans
        (state.trans ?_)
      · region
      · region
      · rw [slice_changes changes (by region)]
        rfl
    · simp only [readMemory, slice_length, word]

/-- The loop over the full blocks. -/
private theorem turns (prog₀ : Program h p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : WriteCall p r n) :
    ∀ {k u heap}, WriteStage h p cell m r n k u heap → k + 64 ≤ n →
      u 8 = r 11 + BitVec.ofNat 64 k → u 19 = 63#64 → u 22 = 0#64 → waiting heap (r 10) = 0 →
      Leads p lib ⟨Service.write.base h + 78#64, u, heap⟩ (Wrote h m r n) := by
  suffices all : ∀ b k u heap, n - k ≤ b → WriteStage h p cell m r n k u heap → k + 64 ≤ n →
      u 8 = r 11 + BitVec.ofNat 64 k → u 19 = 63#64 → u 22 = 0#64 → waiting heap (r 10) = 0 →
      Leads p lib ⟨Service.write.base h + 78#64, u, heap⟩ (Wrote h m r n) from
    fun {k u heap} => all (n - k) k u heap le_rfl
  intro b
  induction b with
  | zero => intro k u heap few _ le; omega
  | succ b next =>
    intro k u heap few stage le u8 u19 u22 wait
    exact turn prog₀ cover keep call stage le u8 u19 u22 wait fun {u heap} =>
      next (k + 64) u heap (by omega)

set_option maxRecDepth 65536 in
/-- The full blocks go to the block function. -/
private theorem blocks (prog₀ : Program h p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : WriteCall p r n)
    (stage : WriteStage h p cell m r n k u heap) (le : k ≤ n) (u8 : u 8 = r 11 + BitVec.ofNat 64 k)
    (u22 : u 22 = BitVec.ofNat 64 f) (wait : waiting heap (r 10) = f)
    (room : f = 0 ∨ f + (n - k) < 64) :
    Leads p lib ⟨Service.write.base h + 62#64, u, heap⟩ (Wrote h m r n) := by
  have fin {k f u heap} := keeping (u := u) (heap := heap) (k := k) (f := f) prog₀ cover keep call
  have loop {k u heap} := turns (u := u) (heap := heap) (k := k) prog₀ cover keep call
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u2, u9, u20, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, copy, changes,
    taken⟩ := stage
  have code := prog.methods .write
  have fits := below prog₀ src
  cases h <;>
  · simp only [Wrote, image, Service.base, Service.code] at code fin loop ⊢
    rv_run code 78 106
    rw [distance _ le, toInt_small (by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · refine fin (k := k) (f := f) ⟨prog, ?_, ?_, ?_, ?_, ?_, s1, s8, s9, s18, s19, s20, s21, s22,
        copy, changes, taken⟩ le ?_ ?_ ?_ wait (by omega)
      all_goals rv_fact
    · obtain rfl : f = 0 := by omega
      refine loop (k := k) ⟨prog, ?_, ?_, ?_, ?_, ?_, s1, s8, s9, s18, s19, s20, s21, s22,
        copy, changes, taken⟩ (by omega) ?_ ?_ ?_ wait
      all_goals rv_fact

set_option maxRecDepth 65536 in
private theorem takes (prog : Program h p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : WriteCall p r n) :
    Leads p lib ⟨Service.write.base h, r, m⟩
      (Returned ⟨Service.write.base h, r, m⟩ [(r 10, 96), (r 2 - 1104#64, 1104)] fun q heap =>
        q 10 = r 10 ∧ Taken h m heap (r 10) (slice m (r 11) n)) := by
  have rest {k f u heap} := blocks (u := u) (heap := heap) (k := k) (f := f) prog cover keep call
  obtain ⟨link, stack, ctx, src, size, one, two, gap⟩ := call
  have code := prog.methods .write
  have fits := below prog src
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.common.slot, prog.common.slotFixed, prog.common.slotValue, prog.common.guard,
      prog.common.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  have least : waiting m (r 10) < 64 := Nat.mod_lt _ (by decide)
  have same {heap : Memory} (c : Changes [(r 2 - 1104#64, 1104)] m heap) :
      Taken h m heap (r 10) (slice m (r 11) 0) :=
    (Taken.none h m (r 10)).elsewhere c (by region)
  cases h <;>
  · simp only [Wrote, image, Service.base, Service.code] at code rest ⊢
    rv_run code
    rw [masked]
    change waiting m (r 10) < 64 at least
    generalize hf : (readLE m (r 10 + 88#64) 8).toNat % 64 = f
    replace hf : waiting m (r 10) = f := hf
    rw [hf] at least
    refine leads_branch (fun h => ?_) fun h => ?_
    · refine rest (k := 0) (f := f) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, same ?_⟩ (Nat.zero_le n) ?_ ?_ ?_ (.inl (by bv_omega))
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
      have dst : Owned p.readable p.writable 1 (r 10 + (20#64 + BitVec.ofNat 64 f), k) :=
        ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
      have src' : Shown p.readable 1 (r 11, k) := ⟨Nat.mod_one _, by dsimp only; region⟩
      have low : k < 2 ^ 64 := by omega
      rv_call leads_copy (n := k) (al := 1) (be := 1) (small := low) cover with
        q heap changes ⟨result, bytes⟩
      rv_run code
      have block : Shown p.readable 1 (r 10 + 20#64, 64) :=
        ⟨Nat.mod_one _, by dsimp only; region⟩
      rename Program _ _ _ _ => ready
      rv_call leads_block _ ready cover with q' heap' changes' state
      rename_i state
      have words := state.trans (congrArg₂ (ShortHash.rounds _)
        (chaining_changes (qs := [(r 10 + 20#64, 76), (r 2 - 1104#64, 1104)]) (m := m)
          (by region) (by region)) rfl)
      have input : slice (Btcd.RiscV.storeLE 8 heap (r 10 + 88#64)
          (readLE m (r 10 + 88#64) 8 + 64#64 - BitVec.ofNat 64 f)) (r 10 + 20#64) 64 =
          buffered m (r 10) ++ slice m (r 11) k := by
        refine (congrArg (slice _ _) hk.symm).trans ?_
        rw [slice_add, buffered, hf]
        congr 1
        · refine slice_changes (qs := [(r 10 + (20#64 + BitVec.ofNat 64 f), k),
            (r 10 + 88#64, 8), (r 2 - 1104#64, 1104)]) ?_ ?_ <;> region
        · rw [word, BitVec.add_assoc]
          refine (slice_changes (qs := [(r 10 + 88#64, 8)]) (m := heap) ?_ ?_).trans
            ((slice_congr bytes).trans
              (slice_changes (qs := [(r 2 - 1104#64, 1104)]) ?_ ?_)) <;> region
      have before := Taken.full (a := slice m (r 11) k) ?_ (words.trans (congrArg _ input)) ?_
      · rv_run code 62
        refine rest (k := k) (f := 0) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, before⟩ big ?_ ?_ ?_ (.inl rfl)
        all_goals try rv_fact
        rw [before.waits, hf, slice_length, hk]
      · rw [hf, slice_length, hk]
      · simp only [readMemory, slice_length, word]
        rw [← room, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · refine rest (k := 0) (f := f) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, same ?_⟩ (Nat.zero_le n) ?_ ?_ ?_ (.inr (by bv_omega))
      all_goals try rv_fact
      rw [← hf]
      simp only [waiting, readMemory]

/-- `Write` takes in the bytes at A1. -/
theorem leads_write (prog : Program h p cell m) (cover : lib.Covers (helpers p))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 1104#64, 1104))
    (ctx : Owned p.readable p.writable 8 (r 10, 96)) (src : Shown p.readable 1 (r 11, n))
    (size : r 12 = BitVec.ofNat 64 n) (one : Apart (r 2 - 1104#64, 1104) (r 10, 96))
    (two : Apart (r 2 - 1104#64, 1104) (r 11, n)) (gap : Apart (r 10, 96) (r 11, n)) :
    Leads p lib ⟨Service.write.base h, r, m⟩
      (Returned ⟨Service.write.base h, r, m⟩ [(r 10, 96), (r 2 - 1104#64, 1104)] fun q heap =>
        q 10 = r 10 ∧ Taken h m heap (r 10) (slice m (r 11) n)) :=
  takes prog cover keep ⟨link, stack, ctx, src, size, one, two, gap⟩

end BtcLean.Impl.ISA.RV64.CoreShortHash
