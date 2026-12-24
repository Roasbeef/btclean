import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.EngineStackCall
import BtcLean.Impl.ISA.SavedStackImages

/-!
  # The copy loop of btcd's getStack on RV64

  getStack copies one slice header of 24 bytes per stack item into a new array.

  Checked claims:
  * One round copies the three words of a header.
  * The whole loop copies every header in order and changes only the new array.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m0 m : Memory} {r : Nat → Word} {st data q : Word} {n k : Nat}

/-- Writing the header that `old` holds at `src` to `dst`. -/
def put (old m : Memory) (dst src : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (dst + 8) (readLE old (src + 8) 8)) (dst + 16)
    (readLE old (src + 16) 8)) dst (readLE old src 8)

/-- Counts below 2^31 compare as signed words. -/
theorem below (lt : k < n) (small : n < 2 ^ 31) :
    (word k).toInt < (word n).toInt := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [word, BitVec.toNat_ofNat]; omega),
    BitVec.toInt_eq_toNat_of_lt (by rw [word, BitVec.toNat_ofNat]; omega), word, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A count below 2^31 survives the 32-bit cast. -/
theorem narrow (small : k < 2 ^ 31) :
    BitVec.signExtend 64 ((word k).truncate 32) = word k := by
  have lt : word k < 2147483648#64 := by
    rw [BitVec.lt_def, word, BitVec.toNat_ofNat]
    change k % 2 ^ 64 < 2147483648
    omega
  generalize word k = x at lt ⊢
  bv_decide

/-- A run that arrives can be continued. -/
theorem follow {s : State} {mid post : State → Prop} (run : CheckedArrives p s mid)
    (rest : ∀ t, mid t → CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨t, path, at_⟩ := run
  obtain ⟨u, more, done⟩ := rest t at_
  exact ⟨u, path.trans more, done⟩

/-- Adding the literal zero. -/
theorem plus_zero (a : Word) : a + 0 = a := BitVec.add_zero a

private theorem skip (a z c : Word) :
    a + (z + (1 * 24 + (-24 + c))) = a + z + c := by
  rw [show (1 : Word) * 24 = 24 by decide, ← BitVec.add_assoc 24,
    show (24 : Word) + -24 = 0 by decide,
    show 0 + c = c from BitVec.zero_add c, BitVec.add_assoc]

private theorem left (lt : k < n) : word n - word k = word (n - k - 1) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j + 1 := ⟨n - k - 1, by omega⟩
  have top : word (k + j + 1) = word k + word j + 1 := by
    rw [word, BitVec.ofNat_add, BitVec.ofNat_add]; rfl
  rw [top, show k + j + 1 - k - 1 = j by omega, BitVec.add_assoc, BitVec.add_comm,
    BitVec.add_sub_cancel]

private theorem place (lt : k < n) (a c : Word) :
    a + ((word n - word k) * 24 + (-24 + c)) = a + word (24 * (n - k - 1)) + c := by
  have tail : word (24 * (n - k - 1)) = 24 * word (n - k - 1) := by
    rw [word, BitVec.ofNat_mul]; rfl
  rw [left lt, tail, BitVec.add_mul, BitVec.mul_comm (word _), BitVec.add_assoc]
  exact skip _ _ _

private theorem spot (lt : k < n) (q c : Word) :
    (word n - word k) * 24 + (-24 + (q + c)) = q + word (24 * (n - k - 1)) + c := by
  rw [← place lt q c]
  generalize (word n - word k) * 24 = x
  generalize (-24 : Word) = y
  ac_rfl

private theorem last (lt : k < n) (small : n < 2 ^ 31) :
    ¬(word n).toNat ≤ (word n - word k + -1).toNat := by
  rw [left lt, BitVec.add_assoc, show (1 : Word) + -1 = 0 by decide, plus_zero, word, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The place after the loop test: the body or the epilogue. -/
def turn (k n : Nat) : Word :=
  if k < n then btcdRV64GetStackBase + 74 else btcdRV64GetStackBase + 192

/-- The loop test selects the place given by `turn`. -/
theorem test (le : k ≤ n) (small : n < 2 ^ 31) :
    (if decide ((word n).toInt ≤ (word k).toInt) = true then btcdRV64GetStackBase + 192#64
      else btcdRV64GetStackBase + 74#64) = turn k n := by
  unfold turn
  rcases Nat.lt_or_ge k n with lt | ge
  · have := below lt small
    rw [ite_eq_right (by rw [decide_eq_true_iff]; omega), ite_eq_left lt]
    rfl
  obtain rfl : k = n := by omega
  rw [ite_eq_left (by simp), ite_eq_right (by omega)]
  rfl

/-- One round of the loop copies one header. -/
theorem round {src dst : Word} (mapped : Mapped btcdRV64GetStackBase btcdRV64GetStack m)
    (ex : TextAccess p btcdRV64GetStackBase btcdRV64GetStack.size)
    (ptr : r 5 = st) (size : r 6 = word n) (i : r 7 = word k) (out : r 10 = q)
    (lt : k < n) (small : n < 2 ^ 31)
    (dataAt : readLE m st 8 = data) (count : readLE m (st + 8) 8 = word n)
    (from_ : src = data + word (24 * (n - k - 1))) (into : dst = q + word (24 * (n - k - 1)))
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead dst 24 btcdRV64Barrier 4)
    (safe : DisjointRead dst 24 btcdRV64GetStackBase btcdRV64GetStack.size)
    (source : ∀ x ∈ [0, 8, 16], DataAccess p.readable (src + x) 8)
    (target : ∀ x ∈ [0, 8, 16], DataAccess p.writable (dst + x) 8)
    (a : DataAccess p.readable st 8) (b : DataAccess p.readable (st + 8) 8) :
    CheckedArrives p ⟨btcdRV64GetStackBase + 74, r, m⟩ (fun t => t.pc = turn (k + 1) n ∧
      t.regs 2 = r 2 ∧ t.regs 5 = st ∧ t.regs 6 = word n ∧ t.regs 7 = word (k + 1) ∧
      t.regs 10 = q ∧ t.regs 27 = r 27 ∧ t.mem = put m m dst src) := by
  have cmp := below lt small
  rv_window mapped ex
  rw [ptr]
  refine ⟨b, ?_⟩
  simp only [count, i]
  rw [narrow (k := k) (by omega), narrow small, ite_eq_left (by rw [decide_eq_true_iff]; exact cmp)]
  rv_window mapped ex
  rw [i, narrow (k := k) (by omega)]
  have inside := last lt small
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact inside)]
  rv_window mapped ex
  have zero (a : Word) : a + ((word n - word k) * 24 + -24) = a + word (24 * (n - k - 1)) := by
    have eq := place lt a 0
    rw [plus_zero, plus_zero] at eq
    exact eq
  rw [ptr, dataAt, zero data, place lt data 8, place lt data 16, ← from_]
  refine ⟨a, by have := source 0 (by decide); rwa [plus_zero] at this, source 8 (by decide),
      source 16 (by decide), ?_⟩
  simp only [size, i]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact inside)]
  rv_window mapped ex
  rw [out, spot lt q 8, ← into]
  refine ⟨target 8 (by decide), ?_⟩
  have mapped1 := mapped_store (off := 8) (n := 8) (v := readLE m (src + 8) 8) safe
      (by decide) mapped
  change CheckedArrives p ⟨_, _, storeLE 8 m (dst + 8) _⟩ _
  rv_window mapped1 ex
  rw [spot lt q 16, ← into]
  refine ⟨target 16 (by decide), ?_⟩
  have mapped2 := mapped_store (off := 16) (n := 8) (v := readLE m (src + 16) 8) safe (by decide)
    mapped1
  change CheckedArrives p ⟨_, _, storeLE 8 _ (dst + 16) _⟩ _
  rv_window mapped2 ex
  have still : readLE (storeLE 8 (storeLE 8 m (dst + 8) (readLE m (src + 8) 8)) (dst + 16)
      (readLE m (src + 16) 8)) btcdRV64Barrier 4 = 0 := by
    rw [← off]
    exact Framed.write (off := 16) (by decide)
      (Framed.write (off := 8) (by decide) fun _ _ _ => rfl) _ _ away
  change DataAccess p.readable btcdRV64Barrier 4 ∧ CheckedArrives p ⟨if decide (BitVec.zeroExtend 64
    (readLE _ btcdRV64Barrier 4) = 0) = true then _ else _, _, _⟩ _
  refine ⟨flag, ?_⟩
  rw [still]
  rw [ite_eq_left (by decide)]
  change CheckedArrives p ⟨btcdRV64GetStackBase + 66, _, _⟩ _
  have mapped3 := mapped_store (off := 0) (n := 8) (v := readLE m src 8) safe (by decide)
    (mapped_store (off := 16) (n := 8) (v := readLE m (src + 16) 8) safe (by decide) mapped1)
  rw [show dst + 0 = dst from plus_zero dst] at mapped3
  rv_window mapped2 ex
  have at_ : (word n - word k) * 24 + (-24 + q) = dst := by
    have eq := spot lt q 0
    rw [plus_zero, plus_zero, ← into] at eq
    exact eq
  rw [at_]
  refine ⟨by have := target 0 (by decide); rwa [plus_zero] at this, ?_⟩
  change CheckedArrives p ⟨_, _, storeLE 8 _ dst _⟩ _
  rv_window mapped3 ex
  rw [size, i, show word k + 1 = word (k + 1) by rw [word, word, BitVec.ofNat_add]; rfl,
    test lt small]
  exact ⟨_, .refl, rfl, rfl, ptr, size, rfl, out, rfl, rfl⟩

/-- The last `k` of `n` headers are copied. -/
def Copied (m0 m : Memory) (q data : Word) (n k : Nat) : Prop :=
  ∀ j, n - k ≤ j → j < n → ∀ x ∈ [(0 : Word), 8, 16],
    readLE m (q + word (24 * j) + x) 8 = readLE m0 (data + word (24 * j) + x) 8

/-- The three field offsets fit in a header, are aligned and are small numbers. -/
theorem small_x {x : Word} (mem : x ∈ [(0 : Word), 8, 16]) :
    x.toNat + 8 ≤ 24 ∧ x.toNat % 8 = 0 ∧ x = word x.toNat := by
  refine ⟨?_, ?_, by simp [word]⟩ <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

/-- The address of a field as one offset from the array. -/
theorem cell {a : Word} {j : Nat} {x : Word} (mem : x ∈ [(0 : Word), 8, 16]) :
    a + word (24 * j) + x = a + word (24 * j + x.toNat) := by
  rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
  congr 2
  exact (small_x mem).2.2

/-- A field of one of the headers is aligned and lies in the array. -/
theorem slot {allow : Word → Prop} {a : Word} {j : Nat} {x : Word}
    (span : Span allow a (24 * n)) (aligned : a.toNat % 8 = 0) (lt : j < n)
    (small : n < 2 ^ 31) (mem : x ∈ [(0 : Word), 8, 16]) :
    DataAccess allow (a + word (24 * j) + x) 8 := by
  have ⟨fit, even, _⟩ := small_x mem
  rw [cell mem]
  have size : (word (24 * j + x.toNat)).toNat = 24 * j + x.toNat := by
    rw [word, BitVec.toNat_ofNat]; omega
  exact Spend.rvSlot span aligned (by omega) (.inr (.inr rfl)) (by omega)

/-- Two different headers do not overlap. -/
theorem apart_cell {a : Word} {i j : Nat} {x : Word} (ne : i ≠ j) (hi : i < n) (hj : j < n)
    (small : n < 2 ^ 31) (mem : x ∈ [(0 : Word), 8, 16]) :
    DisjointRead (a + word (24 * i)) 24 (a + word (24 * j) + x) 8 := by
  have ⟨fit, _, _⟩ := small_x mem
  rw [cell mem]
  refine DisjointRead.atOffsets a fun b => ?_
  have := b.isLt
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 24 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt
      (show b.val < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 24 * j + x.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 24 * j + x.toNat + b.val < 2 ^ 64 by omega)]
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · rw [show 2 ^ 64 - 24 * i + (24 * j + x.toNat + b.val) =
      24 * (j - i) + x.toNat + b.val + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Writing a header changes only its 24 bytes. -/
theorem put_frame (old m : Memory) (dst src : Word) : Framed m (put old m dst src) dst 24 := by
  unfold put
  have last := Framed.write (off := 0) (v := readLE old src 8) (width := 8) (by decide)
    (Framed.write (off := 16) (v := readLE old (src + 16) 8) (width := 8) (by decide)
      (Framed.write (m := m) (heap := m) (off := 8) (v := readLE old (src + 8) 8) (width := 8)
          (size := 24) (sp := dst)
        (by decide) fun _ _ _ => rfl))
  rwa [plus_zero] at last

/-- The written header can be read back. -/
theorem put_read (old m : Memory) (dst src : Word) {x : Word}
    (mem : x ∈ [(0 : Word), 8, 16]) : readLE (put old m dst src) (dst + x) 8 = readLE old
        (src + x) 8 := by
  have low (y z v : Word) (m : Memory)
      (h : ∀ i : Fin 8, 8 ≤ (z + BitVec.ofNat 64 i.val - y).toNat) :
      readLE (storeLE 8 m (dst + y) v) (dst + z) 8 = readLE m (dst + z) 8 :=
    (DisjointRead.atOffsets dst h).read_store _ _
  unfold put
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · rw [plus_zero, plus_zero, Scan.read_eight]
  · have a := low 0 8 (readLE old src 8) (storeLE 8 (storeLE 8 m (dst + 8) (readLE old (src + 8) 8))
      (dst + 16) (readLE old (src + 16) 8)) (by decide)
    rw [plus_zero] at a
    rw [a, low 16 8 _ _ (by decide), Scan.read_eight]
  have a := low 0 16 (readLE old src 8) (storeLE 8 (storeLE 8 m (dst + 8) (readLE old (src + 8) 8))
    (dst + 16) (readLE old (src + 16) 8)) (by decide)
  rw [plus_zero] at a
  rw [a, Scan.read_eight]

/-- The loop copies the remaining headers from the top of the stack down. -/
theorem copies (few : n < 2 ^ 31)
    (method : Mapped btcdRV64GetStackBase btcdRV64GetStack m0)
    (ex : TextAccess p btcdRV64GetStackBase btcdRV64GetStack.size)
    (record : DataAccess p.readable st 8 ∧ DataAccess p.readable (st + 8) 8)
    (fields : readLE m0 st 8 = data ∧ readLE m0 (st + 8) 8 = word n)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m0 btcdRV64Barrier 4 = 0)
    (source : Span p.readable data (24 * n)) (sourceAligned : data.toNat % 8 = 0)
    (target : Span p.writable q (24 * n)) (targetAligned : q.toNat % 8 = 0)
    (code : DisjointRead q (24 * n) btcdRV64GetStackBase btcdRV64GetStack.size)
    (barrier : DisjointRead q (24 * n) btcdRV64Barrier 4)
    (header : DisjointRead q (24 * n) st 8 ∧ DisjointRead q (24 * n) (st + 8) 8)
    (apart : DisjointRead q (24 * n) data (24 * n)) (todo : Nat) :
    ∀ (k : Nat) (r : Nat → Word) (m : Memory), k + todo = n → r 5 = st → r 6 = word n →
      r 7 = word k → r 10 = q → Framed m0 m q (24 * n) → Copied m0 m q data n k →
      CheckedArrives p ⟨turn k n, r, m⟩ fun t => t.pc = btcdRV64GetStackBase + 192 ∧
        t.regs 2 = r 2 ∧ t.regs 6 = word n ∧ t.regs 10 = q ∧ t.regs 27 = r 27 ∧
        Framed m0 t.mem q (24 * n) ∧ Copied m0 t.mem q data n n := by
  induction todo with
  | zero =>
    intro k r m sum _ size _ out frame done
    obtain rfl : k = n := by omega
    exact ⟨_, .refl, by simp [turn], rfl, size, out, rfl, frame, done⟩
  | succ todo ih =>
    intro k r m sum ptr size i out frame done
    have lt : k < n := by omega
    have idx : n - k - 1 < n := by omega
    have fit : (word (24 * (n - k - 1))).toNat + 24 ≤ 24 * n := by
      rw [word, BitVec.toNat_ofNat]; omega
    have inside {a : Word} {j : Nat} (h : DisjointRead q (24 * n) a j) :
        DisjointRead (q + word (24 * (n - k - 1))) 24 a j := by
      have := h.storeField _ 24 fit
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [turn, ite_eq_left lt]
    obtain ⟨⟨pc, r1, m1⟩, run, at_, sp, ptr1, size1, i1, out1, thread, mem⟩ :=
      round (frame.mapped code method) ex ptr size i out lt few
        ((frame _ _ header.1).trans fields.1) ((frame _ _ header.2).trans fields.2) rfl rfl flag
        ((frame _ _ barrier).trans off) (inside barrier) (inside code)
        (fun x mem => slot source sourceAligned idx few mem)
        (fun x mem => slot target targetAligned idx few mem) record.1 record.2
    dsimp only at at_ sp ptr1 size1 i1 out1 thread mem
    subst pc m1
    have changed := put_frame m m (q + word (24 * (n - k - 1))) (data + word (24 * (n - k - 1)))
    have next : Framed m0 (put m m (q + word (24 * (n - k - 1))) (data + word (24 * (n - k - 1))))
        q (24 * n) := fun a j h => (changed a j (inside h)).trans (frame a j h)
    have copied : Copied m0 (put m m (q + word (24 * (n - k - 1)))
        (data + word (24 * (n - k - 1)))) q data n (k + 1) := by
      intro j low high x mem
      by_cases eq : j = n - k - 1
      · subst eq
        rw [put_read _ _ _ _ mem]
        refine frame _ _ ?_
        have ⟨fit, _, _⟩ := small_x mem
        rw [cell mem]
        exact apart.field _ 8 (by omega)
      exact (changed _ _ (apart_cell (Ne.symm eq) idx high few mem)).trans
        (done j (by omega) high x mem)
    obtain ⟨t, rest, pc, sp', size', out', thread', result⟩ :=
      ih (k + 1) r1 _ (by omega) ptr1 size1 i1 out1 next copied
    exact ⟨t, run.trans rest, pc, sp'.trans sp, size', out', thread'.trans thread, result⟩

end BtcLean.Impl.ISA.RV64.SavedStack
