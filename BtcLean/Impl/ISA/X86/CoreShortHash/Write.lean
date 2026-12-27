import BtcLean.Impl.ISA.X86.CoreSha256.Write
import BtcLean.Impl.ISA.X86.CoreShortHash.FillCopy
import BtcLean.Impl.ISA.X86.CoreShortHash.TailCopy
import BtcLean.Impl.ISA.X86.CoreShortHash.WriteStage

/-!
  # Write of Core's SHA-1 and RIPEMD-160 on x86-64

  `Write` fills a started block, compresses the full blocks of the input and
  keeps the rest in the buffer. Both copies are inlined, and the loop calls the
  block function for each block. Both classes have the same instructions at
  different addresses.

  Checked claims:
  * `leads_write`: afterwards the object took in the input. The function
    writes only to the object and to 216 bytes below the return address.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (Taken waiting buffered chaining chaining_changes)
open BtcLean.Impl.ISA.Core.Sha (slice slice_add slice_changes slice_length slice_congr)
open CoreSha256 (masked)
open Wide

variable {h : ShortHash} {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {n k w : Nat}

/-- The return of `Write`. -/
private abbrev Wrote (h : ShortHash) (m : Memory) (r : Nat → Word) (f : Flags) (fs : Word)
    (n : Nat) : State → Prop :=
  Returned saved ⟨Service.write.base h, r, f, m, fs⟩ [(r 7, 96), (r 4 - 216#64, 216)]
    fun q heap => q 0 = r 7 ∧ Taken h m heap (r 7) (slice m (r 6) n)

private theorem distance (x : Word) (le : k ≤ n) :
    x + BitVec.ofNat 64 n - (x + BitVec.ofNat 64 k) = BitVec.ofNat 64 (n - k) := by
  bv_omega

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
private theorem closing (prog₀ : Program h p fs m) (call : WriteCall p m r n)
    (stage : WriteStage h p fs m r n n u heap) :
    Leads p lib ⟨Service.write.base h + 117#64, u, g, heap, fs⟩ (Wrote h m r f fs n) := by
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u4, u5, u12, u14, u15, df', s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have guard := prog₀.guard
  have guardFixed := prog₀.guardFixed
  cases h <;>
  · simp only [Wrote, image, Service.base] at code ⊢
    x_run code
    x_run code
    x_return
    exact ⟨trivial, taken⟩

set_option maxRecDepth 65536 in
/-- The rest of the input goes to the buffer. -/
private theorem keeping (prog₀ : Program h p fs m) (call : WriteCall p m r n)
    (stage : WriteStage h p fs m r n k u heap) (le : k ≤ n) (u0 : u 0 = BitVec.ofNat 64 (n - k))
    (u3 : u 3 = r 6 + BitVec.ofNat 64 k) (u13 : u 13 = BitVec.ofNat 64 w)
    (wait : waiting heap (r 7) = w) (room : w + (n - k) < 64) :
    Leads p lib ⟨Service.write.base h + 112#64, u, g, heap, fs⟩ (Wrote h m r f fs n) := by
  have fin {u g heap} := closing (lib := lib) (u := u) (heap := heap) (g := g) (f := f) prog₀ call
  have tail {u g heap x} := leads_tail_copy (h := h) (p := p) (lib := lib) (fs := fs) (u := u)
    (g := g) (m := heap) (x := x) (post := Wrote h m r f fs n)
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u4, u5, u12, u14, u15, df', s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have fits := below src
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left] at u0 room
  cases h <;>
  · simp only [Wrote, Stored, image, Service.base] at code fin tail ⊢
    x_run code 117 160
    refine leads_branch (fun h => ?_) fun h => ?_
    · have dst : Owned (reads p) (writes p) 1 (r 7 + (BitVec.ofNat 64 w + 20#64), j) := by
        rw [BitVec.add_comm (BitVec.ofNat 64 w)]
        exact
        ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
      have src' : Shown (reads p) 1 (r 6 + BitVec.ofNat 64 k, j) :=
        ⟨Nat.mod_one _, by dsimp only; region⟩
      have some : 0 < j := by bv_omega
      x_run code 165
      refine tail (x := j) ‹_› ?_ ⟨some, by omega, ?_, ?_, ?_, ?_⟩ ?_
      · x_fact
      · x_fact
      · simpa only [↓readPut, u3] using src'
      · simpa only [↓readPut] using dst
      · simp only [↓readPut]
        region
      intro q g heap' prog' kept df' part
      simp only [↓readPut] at part
      have moved := part.changes
      have bytes : Copy _ _ _ _ j := part.whole fun _ _ => trivial
      have code := prog'.methods .write
      simp only [image] at code
      have input : slice heap' (r 7 + 20#64 + word w) j = slice m (r 6 + word k) j := by
        rw [word, BitVec.add_assoc, BitVec.add_comm 20#64]
        exact (slice_congr bytes).trans (slice_changes changes (by region))
      have rest : Changes [(r 7 + 20#64, 64)] heap heap' := by region
      have old : slice heap' (r 7 + 20#64) w = slice heap (r 7 + 20#64) w := by
        rcases Nat.eq_zero_or_pos w with rfl | pos
        · rfl
        · refine slice_changes moved ?_
          rw [BitVec.add_comm (BitVec.ofNat 64 w)]
          region
      clear moved bytes dst src'
      x_run code 117
      refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try x_fact
      rw [slice_add]
      refine taken.trans (.short ?_ ?_ ?_ ?_ ?_)
      · rw [wait, slice_length]
        omega
      · refine chaining_changes (qs := [(r 7 + 20#64, 76)]) ?_ ?_ <;> region
      · simp only [readMemory, slice_length, word]
      · rw [wait]
        refine Eq.trans ?_ old
        refine slice_changes (qs := [(r 7 + 88#64, 8)]) ?_ ?_ <;> region
      · rw [wait, slice_length, ← input, word]
        change slice _ (r 7 + 20#64 + BitVec.ofNat 64 w) j = _
        refine slice_changes (qs := [(r 7 + 88#64, 8)]) ?_ ?_ <;> region
    · obtain rfl : j = 0 := by bv_omega
      refine fin ⟨prog, u4, u5, u12, u14, u15, df', s13, s12, s5, s3, copy, changes, taken⟩

set_option maxRecDepth 65536 in
/-- One turn of the loop over the full blocks. -/
private theorem turn (prog₀ : Program h p fs m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n)
    (stage : WriteStage h p fs m r n k u heap) (le : k + 64 ≤ n)
    (u3 : u 3 = r 6 + BitVec.ofNat 64 k) (u13 : u 13 = 0#64) (wait : waiting heap (r 7) = 0)
    (more : ∀ {u g heap}, WriteStage h p fs m r n (k + 64) u heap → k + 64 + 64 ≤ n →
      u 3 = r 6 + BitVec.ofNat 64 (k + 64) → u 13 = 0#64 → waiting heap (r 7) = 0 →
      Leads p lib ⟨Service.write.base h + 80#64, u, g, heap, fs⟩ (Wrote h m r f fs n)) :
    Leads p lib ⟨Service.write.base h + 80#64, u, g, heap, fs⟩ (Wrote h m r f fs n) := by
  have fin {k w u g heap} := keeping (lib := lib) (u := u) (heap := heap) (g := g) (f := f) (k := k)
    (w := w) prog₀ call
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u4, u5, u12, u14, u15, df', s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have fits := below src
  have chunk : Shown (reads p) 1 (r 6 + BitVec.ofNat 64 k, 64) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have left : r 6 + BitVec.ofNat 64 n - (r 6 + (BitVec.ofNat 64 k + 64#64)) =
      BitVec.ofNat 64 (n - (k + 64)) := by bv_omega
  cases h <;>
  · simp only [Wrote, image, Service.base] at code fin more ⊢
    x_run code
    rename Program _ _ _ _ => ready
    x_call leads_block _ ready with q heap' changes' state
    rename_i state
    x_run code 112 80
    simp only [left]
    have now := taken.trans (out := storeLE 8 heap' (r 7 + 88#64)
      (readLE heap (r 7 + 88#64) 8 + 64#64)) (b := slice m (r 6 + word k) 64) (.full ?_ ?_ ?_)
    · rw [← slice_add] at now
      have zero : waiting (storeLE 8 heap' (r 7 + 88#64)
          (readLE heap (r 7 + 88#64) 8 + 64#64)) (r 7) = 0 := by
        rw [now.waits, slice_length]
        have old := taken.waits
        rw [slice_length] at old
        omega
      rw [toInt_small (by omega)]
      refine leads_branch (fun h => ?_) fun h => ?_
      · refine more ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, now⟩ (by omega) ?_ ?_ zero
        all_goals try x_fact
        rw [BitVec.ofNat_add]
      · refine fin (k := k + 64) (w := 0) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          now⟩ le ?_ ?_ ?_ zero (by omega)
        all_goals try x_fact
        rw [BitVec.ofNat_add]
    · rw [wait, slice_length]
    · rw [buffered, wait]
      refine (chaining_changes (qs := [(r 7 + 88#64, 8)]) (m := heap') ?_ ?_).trans
        (state.trans ?_)
      · region
      · region
      · refine congrArg₂ (ShortHash.rounds _)
          (chaining_changes (qs := [(r 4 - 216#64, 216)]) (by region) (by region))
          (slice_changes (qs := [(r 7, 96), (r 4 - 216#64, 216)]) (by region) (by region))
    · simp only [readMemory, slice_length, word]

/-- The loop over the full blocks. -/
private theorem turns (prog₀ : Program h p fs m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n) :
    ∀ {k u g heap}, WriteStage h p fs m r n k u heap → k + 64 ≤ n →
      u 3 = r 6 + BitVec.ofNat 64 k → u 13 = 0#64 → waiting heap (r 7) = 0 →
      Leads p lib ⟨Service.write.base h + 80#64, u, g, heap, fs⟩ (Wrote h m r f fs n) := by
  suffices all : ∀ b k u g heap, n - k ≤ b → WriteStage h p fs m r n k u heap → k + 64 ≤ n →
      u 3 = r 6 + BitVec.ofNat 64 k → u 13 = 0#64 → waiting heap (r 7) = 0 →
      Leads p lib ⟨Service.write.base h + 80#64, u, g, heap, fs⟩ (Wrote h m r f fs n) from
    fun {k u g heap} => all (n - k) k u g heap le_rfl
  intro b
  induction b with
  | zero => intro k u g heap few _ le; omega
  | succ b next =>
    intro k u g heap few stage le u3 u13 wait
    exact turn prog₀ keep call stage le u3 u13 wait fun {u g heap} =>
      next (k + 64) u g heap (by omega)

set_option maxRecDepth 65536 in
/-- The full blocks go to the block function. -/
private theorem blocks (prog₀ : Program h p fs m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n) (stage : WriteStage h p fs m r n k u heap) (le : k ≤ n)
    (u3 : u 3 = r 6 + BitVec.ofNat 64 k) (u13 : u 13 = BitVec.ofNat 64 w)
    (wait : waiting heap (r 7) = w) (room : w = 0 ∨ w + (n - k) < 64) :
    Leads p lib ⟨Service.write.base h + 66#64, u, g, heap, fs⟩ (Wrote h m r f fs n) := by
  have fin {k w u g heap} := keeping (lib := lib) (u := u) (heap := heap) (g := g) (f := f) (k := k)
    (w := w) prog₀ call
  have loop {k u g heap} := turns (f := f) (g := g) (u := u) (heap := heap) (k := k) prog₀ keep call
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  obtain ⟨prog, u4, u5, u12, u14, u15, df', s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have fits := below src
  cases h <;>
  · simp only [Wrote, image, Service.base] at code fin loop ⊢
    x_run code 80 112
    simp only [distance _ le]
    rw [toInt_small (by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · refine fin (k := k) (w := w) ⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, s13, s12, s5, s3, copy, changes,
        taken⟩ le ?_ ?_ ?_ wait (by omega)
      all_goals x_fact
    · obtain rfl : w = 0 := by omega
      x_run code 80
      refine loop (k := k) ⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, s13, s12, s5, s3, copy, changes, taken⟩
        (by omega) ?_ ?_ wait
      all_goals x_fact

/-- The object after a started block is filled and compressed. -/
private theorem completed {first heap' : Memory} {a : Word} {b : Word} (call : WriteCall p m r n)
    (hw : waiting m (r 7) = w) (hk : w + k = 64) (big : k ≤ n)
    (least : w < 64) (started : 0 < w)
    (frame : Changes [(r 4 - 216#64, 216)] m first)
    (moved : Changes [(r 7 + (20#64 + BitVec.ofNat 64 w), k)] first heap)
    (bytes : Copy first heap (r 7 + (20#64 + BitVec.ofNat 64 w)) (r 6) k)
    (value : a = readLE m (r 7 + 88#64) 8 + 64#64 - BitVec.ofNat 64 w)
    (changes : Changes [(r 4 + 18446744073709551400#64, 152), (r 7, 20)]
      (storeLE 8 (storeLE 8 heap (r 7 + 88#64) a) (r 4 + 18446744073709551552#64) b) heap')
    (state : chaining heap' (r 7) = h.rounds
      (chaining (storeLE 8 (storeLE 8 heap (r 7 + 88#64) a)
        (r 4 + 18446744073709551552#64) b) (r 7))
      (slice (storeLE 8 (storeLE 8 heap (r 7 + 88#64) a) (r 4 + 18446744073709551552#64) b)
        (r 7 + 20#64) 64)) : Taken h m heap' (r 7) (slice m (r 6) k) := by
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  have fits := below src
  have some : 0 < k := by omega
  have dst : Owned (reads p) (writes p) 1 (r 7 + (20#64 + BitVec.ofNat 64 w), k) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  have src' : Shown (reads p) 1 (r 6, k) := ⟨Nat.mod_one _, by dsimp only; region⟩
  have words := chaining_changes (qs := [(r 7 + 20#64, 76), (r 4 - 216#64, 216)]) (m := m)
    (heap := storeLE 8 (storeLE 8 heap (r 7 + 88#64) a) (r 4 + 18446744073709551552#64) b)
    (ctx := r 7) (by region) (by region)
  have input : slice (storeLE 8 (storeLE 8 heap (r 7 + 88#64) a) (r 4 + 18446744073709551552#64) b)
      (r 7 + 20#64) 64 = buffered m (r 7) ++ slice m (r 6) k := by
    refine (congrArg (slice _ _) hk.symm).trans ?_
    rw [slice_add, buffered, hw]
    congr 1
    · refine slice_changes (qs := [(r 7 + (20#64 + BitVec.ofNat 64 w), k), (r 7 + 88#64, 8),
        (r 4 - 216#64, 216)]) ?_ ?_ <;> region
    · rw [word, BitVec.add_assoc]
      refine (slice_changes (qs := [(r 7 + 88#64, 8), (r 4 - 216#64, 216)]) (m := heap)
        ?_ ?_).trans ((slice_congr bytes).trans
          (slice_changes (qs := [(r 4 - 216#64, 216)]) ?_ ?_)) <;> region
  rw [words, input] at state
  refine .full ?_ state ?_
  · rw [hw, slice_length, hk]
  · have room : 64#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 k := by bv_omega
    simp only [readMemory, slice_length, word]
    rw [value, ← room, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

set_option maxRecDepth 65536 in
/-- A started block is filled and compressed. -/
private theorem filling (prog₀ : Program h p fs m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n) (stage : WriteStage h p fs m r n 0 u heap)
    (frame : Changes [(r 4 - 216#64, 216)] m heap) (u3 : u 3 = r 6) (u6 : u 6 = r 6)
    (u7 : u 7 = r 7) (u13 : u 13 = BitVec.ofNat 64 w) (hw : waiting m (r 7) = w)
    (least : w < 64) (started : 0 < w) (more : 64 ≤ w + n) :
    Leads p lib ⟨Service.write.base h + 280#64, u, g, heap, fs⟩ (Wrote h m r f fs n) := by
  have rest {k w u g heap} := blocks (u := u) (heap := heap) (k := k) (w := w) (g := g) (f := f)
    prog₀ keep call
  have copied {u g heap x} := leads_fill_copy (h := h) (p := p) (lib := lib) (fs := fs) (u := u)
    (g := g) (m := heap) (x := x) (post := Wrote h m r f fs n)
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := id call
  obtain ⟨prog, u4, u5, u12, u14, u15, df', s13, s12, s5, s3, copy, changes, taken⟩ := stage
  have code := prog.methods .write
  have fits := below src
  obtain ⟨k, hk⟩ : ∃ k, w + k = 64 := ⟨64 - w, by omega⟩
  have some : 0 < k := by omega
  have big : k ≤ n := by bv_omega
  have small : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    omega
  have wide : (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 k := by bv_omega
  have room : 64#64 - BitVec.ofNat 64 w = (BitVec.ofNat 32 k).setWidth 64 := by bv_omega
  have dst : Owned (reads p) (writes p) 1 (r 7 + (20#64 + BitVec.ofNat 64 w), k) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  have src' : Shown (reads p) 1 (r 6, k) := ⟨Nat.mod_one _, by dsimp only; region⟩
  cases h <;>
  · simp only [Wrote, Filled, image, Service.base] at code rest copied ⊢
    x_run code 296
    simp only [room]
    refine copied (x := BitVec.ofNat 32 k) ‹_› ?_ ?_ ?_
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
    simp only [image] at code
    x_run code
    simp only [wide]
    have block : Shown (reads p) 1 (r 7 + 20#64, 64) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    rename Program _ _ _ _ => ready
    x_call leads_block _ ready with q' heap' changes' state
    rename_i state
    have before := completed call hw hk big least started frame moved bytes rfl changes' state
    x_run code 66
    refine rest (k := k) (w := 0) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, before⟩ big
      ?_ ?_ ?_ (.inl rfl)
    all_goals try x_fact
    rw [before.waits, hw, slice_length, hk]

set_option maxRecDepth 65536 in
private theorem takes (prog : Program h p fs m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n) :
    Leads p lib ⟨Service.write.base h, r, f, m, fs⟩ (Wrote h m r f fs n) := by
  have rest {k w u g heap} := blocks (u := u) (heap := heap) (k := k) (w := w) (g := g) (f := f)
    prog keep call
  have fill {w u g heap} := filling (u := u) (heap := heap) (w := w) (g := g) (f := f) prog
    keep call
  obtain ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩ := call
  have code := prog.methods .write
  have fits := below src
  obtain ⟨guard, guardFixed⟩ := (⟨prog.guard, prog.guardFixed⟩ : _ ∧ _)
  have least : waiting m (r 7) < 64 := Nat.mod_lt _ (by decide)
  have same {heap : Memory} (c : Changes [(r 4 - 216#64, 216)] m heap) :
      Taken h m heap (r 7) (slice m (r 6) 0) := (Taken.none h m (r 7)).elsewhere c (by region)
  cases h <;>
  · simp only [Wrote, image, Service.base] at code rest fill ⊢
    x_run code
    simp only [masked]
    change waiting m (r 7) < 64 at least
    generalize hw : (readLE m (r 7 + 88#64) 8).toNat % 64 = w
    replace hw : waiting m (r 7) = w := hw
    rw [hw] at least
    have low : BitVec.setWidth 64 (BitVec.ofNat 32 w) = BitVec.ofNat 64 w := by bv_omega
    simp only [low]
    refine leads_branch (fun h => ?_) fun h => ?_
    · have h : w = 0 := by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      refine rest (k := 0) (w := w) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        same ?_⟩ (Nat.zero_le n) ?_ ?_ ?_ (.inl h)
      all_goals try x_fact
      rw [← hw]
      simp only [waiting, readMemory]
    · have started : 0 < w := Nat.pos_of_ne_zero fun none => h (by rw [none])
      x_run code
      refine leads_branch (fun h => ?_) fun h => ?_
      · refine fill
          ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, same ?_⟩ ?_ ?_ ?_ ?_ ?_ hw least
          started (by bv_omega)
        all_goals x_fact
      · refine rest (k := 0) (w := w) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          same ?_⟩ (Nat.zero_le n) ?_ ?_ ?_ (.inr (by bv_omega))
        all_goals try x_fact
        rw [← hw]
        simp only [waiting, readMemory]

/-- `Write` takes in the bytes at RSI. -/
theorem leads_write (prog : Program h p fs m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 216#64, 216)) (top : Shown (reads p) 8 (r 4, 8))
    (ctx : Owned (reads p) (writes p) 1 (r 7, 96)) (src : Shown (reads p) 1 (r 6, n))
    (size : r 2 = BitVec.ofNat 64 n) (one : Apart (r 4 - 216#64, 224) (r 7, 96))
    (two : Apart (r 4 - 216#64, 224) (r 6, n)) (gap : Apart (r 7, 96) (r 6, n)) :
    Leads p lib ⟨Service.write.base h, r, f, m, fs⟩
      (Returned saved ⟨Service.write.base h, r, f, m, fs⟩
        [(r 7, 96), (r 4 - 216#64, 216)] fun q heap =>
          q 0 = r 7 ∧ Taken h m heap (r 7) (slice m (r 6) n)) :=
  takes prog keep ⟨link, df, stack, top, ctx, src, size, one, two, gap⟩

end BtcLean.Impl.ISA.X86.CoreShortHash
