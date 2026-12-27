import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Site

/-!
# The start of `AddCoin`

The function saves its registers. It does nothing for a coin with an unspendable script.

Checked claims:

* `storeStart`: the first part of the function, with the test of the script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {d cell : Word} {r u : Nat → Word} {m heap : Memory}

/-- The registers and the frame of `AddCoin`. -/
structure StoreFrame (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (r u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  held : FrameHeld p lib H cell 128 104 storeSaves storeSame r u heap
  /-- The object of the caller. -/
  u9 : u 9 = r 12
  /-- The cache. -/
  u18 : u 18 = v
  /-- The outpoint. -/
  u20 : u 20 = r 11
  /-- Whether the caller allows that a coin is replaced. -/
  u22 : u 22 = r 13
  /-- The guard. -/
  u23 : u 23 = cell

/-- The function has its frame. It has changed only the stack. -/
abbrev StoreOpened (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  StoreFrame p lib H cell v r u heap ∧ Changes [(r 2 - 4480#64, 4480)] m heap

/-- The script of a spendable coin. -/
theorem spendable_iff : c.isSpendable = true ↔ c.output.scriptPubKey.code.val.head? ≠ some 0x6a ∧
    c.output.scriptPubKey.code.val.length ≤ 10000 := by
  have iff := Script.isUnspendable_iff c.output.scriptPubKey
  unfold Coin.isSpendable
  cases eq : c.output.scriptPubKey.isUnspendable <;> rw [eq] at iff
  · simp only [Bool.false_eq_true, false_iff, not_or, Nat.not_lt] at iff
    simpa using iff
  · simp only [true_iff] at iff
    simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_and, Nat.not_le]
    exact fun ne => iff.resolve_left ne

/-- The test of the first byte. -/
theorem first_byte {bytes : List UInt8} (same : Spells d bytes m) (some : 0 < bytes.length) :
    readLE m d 1 = 106#64 ↔ bytes.head? = .some 0x6a := by
  have byte := same 0 some
  rw [show d + Tokenizer.word 0 = d by simp [Tokenizer.word]] at byte
  cases bytes with
  | nil => simp at some
  | cons b bs =>
    rw [List.getElem_cons_zero] at byte
    rw [List.head?_cons, Option.some.injEq, ← UInt8.toBitVec_inj, ← byte]
    simp only [readLE, Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.add_zero]
    generalize m d = x
    change _ ↔ x = 106#8
    clear byte same some
    constructor <;> intro eq <;> bv_decide

/-- A script apart from the stack is not as large as the address space. -/
theorem script_room {a : Word} {n : Nat} (gap : Apart (a, 4480) (d, n))
    (one : a.toNat + 4480 ≤ 2 ^ 64) (two : d.toNat + n < 2 ^ 64) : n + 29 < 2 ^ 64 := by
  by_contra! many
  have sum : (a + 29#64).toNat = a.toNat + 29 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine gap (a + 29#64) ?_ ?_
  · rw [Hits, BitVec.add_comm, BitVec.add_sub_cancel]
    change 29 < 4480
    omega
  · rw [Hits, BitVec.toNat_sub, sum]
    dsimp only
    omega

/-- The size word of a long script as a signed number. The function subtracts 29 from it. -/
theorem long_size {n : Nat} {a : Word} (long : 28 < n) (wrap : n + 29 < 2 ^ 64)
    (size : readLE m a 4 = BitVec.ofNat 64 (n + 29)) :
    28#64 < BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m a 4)) ∧
      BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m a 4)) ≠ 29#64 ∧
      (10000#64 < BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.signExtend 64
        (BitVec.setWidth 32 (readLE m a 4)) + 18446744073709551587#64)) ↔ 10000 < n) := by
  have low : readLE m a 4 < 4294967296#64 := by
    simp only [readLE]
    bv_decide
  have num : (readLE m a 4).toNat = n + 29 := by
    rw [size, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt wrap
  have more : 57#64 < readLE m a 4 := by
    rw [BitVec.lt_def, num]
    change 57 < _
    omega
  have iff : 10000 < n ↔ 10029#64 < readLE m a 4 := by
    rw [BitVec.lt_def, num]
    change _ ↔ 10029 < _
    omega
  rw [iff]
  clear size num iff
  generalize readLE m a 4 = x at *
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem storeStart (site : StoreSite p lib H B v coins s w under G o c d cell r m) :
    Leads p lib ⟨coreRV64AddCoinBase, r, m⟩ fun t =>
      c.isSpendable = true ∧ Reached (coreRV64AddCoinBase + 80#64)
        (StoreOpened p lib H cell v r m) t ∨
      c.isSpendable = false ∧ Reached (coreRV64AddCoinBase + 390#64)
        (StoreOpened p lib H cell v r m) t := by
  obtain ⟨setting, link, stack, stackTaken, holds, off, view, -, -, -, coin, apart, block, -, -⟩ :=
    site
  obtain ⟨object, taken, value, unspent, script, valid, origin, high⟩ := coin
  obtain ⟨size, place, wrap, spells⟩ := script
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  have gap := apart _ (List.mem_append_right _ (.head _))
  have start := fun (out : Memory) (still : Frozen p m out) => setting.frozen still
  rw [BitVec.add_assoc] at size
  change readLE m (r 12 + 36#64) 4 = _ at size
  have code' := setting.code .addCoin
  replace size := fun _ : Unit => size
  rv_run code' 62
  rw [ite_eq_right unspent]
  rv_run code' 62
  refine leads_known (known := fun q => q 15 =
      BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (r 12 + 36#64) 4)) ∧ q 14 = 28#64 ∧
    q 2 = r 2 - 128#64 ∧ q 9 = r 12 ∧ q 12 = r 12 ∧ q 18 = v ∧ q 20 = r 11 ∧ q 22 = r 13 ∧
    q 23 = cell ∧ Keeps storeSame q r) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro q ⟨q15, q14, q2, q9, q12, q18, q20, q22, q23, same⟩
  refine leads_pause (known := fun out => Changes [(r 2 - 4480#64, 4480)] m out ∧
    SavedAt r out storeSaves ∧ readLE out (r 2 - 104#64) 8 = readLE m cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro out ⟨all, saved, sg⟩
  have still : Frozen p m out := changes_frozen all (by simpa using stack.write)
  have setting := start out still
  have go (u : Nat → Word) (top : u 2 = q 2) (mine : Keeps [3, 4, 9, 18, 20, 22, 23, 27] u q) :
      StoreOpened p lib H cell v r m u out := by
    have guarded : readLE out (r 2 - 104#64) 8 = readLE out cell 8 := by
      rw [sg]
      exact (read_copied (fixed_copy still guardFixed)).symm
    exact ⟨⟨⟨setting, top.trans q2, fun i mem => (mine i (by revert i; decide)).trans (same i mem),
      saved, guarded⟩, (mine 9 (by decide)).trans q9, (mine 18 (by decide)).trans q18,
      (mine 20 (by decide)).trans q20, (mine 22 (by decide)).trans q22,
      (mine 23 (by decide)).trans q23⟩, all⟩
  have low : readLE out (r 12 + 8#64) 1 = readLE m (r 12 + 8#64) 1 := by rv_fact
  have ptr : readLE out (r 12 + 8#64) 8 = readLE m (r 12 + 8#64) 8 := by rv_fact
  have code' := setting.code .addCoin
  have ends (u : Nat → Word) (top : u 2 = q 2)
      (mine : Keeps [3, 4, 9, 18, 20, 22, 23, 27] u q) (x : Word)
      (at_ : x = if c.isSpendable then coreRV64AddCoinBase + 80#64 else
        coreRV64AddCoinBase + 390#64) : Leads p lib ⟨x, u, out⟩ fun t =>
      c.isSpendable = true ∧ Reached (coreRV64AddCoinBase + 80#64)
        (StoreOpened p lib H cell v r m) t ∨
      c.isSpendable = false ∧ Reached (coreRV64AddCoinBase + 390#64)
        (StoreOpened p lib H cell v r m) t := by
    rw [at_]
    cases c.isSpendable
    · exact .done (.inr ⟨rfl, rfl, go u top mine⟩)
    · exact .done (.inl ⟨rfl, rfl, go u top mine⟩)
  clear go start saved sg guard slotValue value origin q23 q22 q20 q18
  have iff := spendable_iff (c := c)
  have whole := object.toShown
  rcases place with ⟨short, rfl⟩ | ⟨long, at_, own, live⟩
  · replace size := size ()
    rw [ite_eq_left short] at size
    clear valid block wrap apart
    generalize c.output.scriptPubKey.code.val = bytes at *
    have less : ¬28 < (BitVec.ofNat 64 bytes.length).toNat := by
      rw [BitVec.toNat_ofNat]
      exact Nat.not_lt.mpr ((Nat.mod_le _ _).trans short)
    have few : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (r 12 + 36#64) 4)) =
        BitVec.ofNat 64 bytes.length := by
      rw [size]
      generalize BitVec.ofNat 64 bytes.length = n at less
      have less : ¬28#64 < n := less
      bv_decide
    rw [few] at q15
    by_cases none : bytes.length = 0
    · have spend : c.isSpendable = true := iff.mpr ⟨by simp [List.length_eq_zero_iff.mp none],
        by omega⟩
      rw [none] at q15
      clear less few size
      rv_run code' 80
      rv_run code' 80
      exact ends _ (by rv_fact) (by rv_keeps) _ (by rw [ite_eq_left spend]; rfl)
    · have some : BitVec.ofNat 64 bytes.length ≠ 0#64 := fun eq => none (by
        have := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this)
      have first := first_byte spells (by omega)
      clear few size
      rv_run code' 80
      rw [ite_eq_right less]
      rv_run code' 80
      rw [ite_eq_right some]
      rv_run code' 80
      by_cases op : bytes.head? = .some 0x6a
      · have byte := first.mpr op
        have spend : ¬c.isSpendable = true := fun yes => (iff.mp yes).1 op
        rw [ite_eq_left byte]
        exact ends _ (by rv_fact) (by rv_keeps) _ (by rw [ite_eq_right spend]; rfl)
      · have byte := fun eq => op (first.mp eq)
        have spend : c.isSpendable = true := iff.mpr ⟨op, by omega⟩
        rw [ite_eq_right byte]
        exact ends _ (by rv_fact) (by rv_keeps) _ (by rw [ite_eq_left spend]; rfl)
  · replace size := size ()
    rw [ite_eq_right (Nat.not_le.mpr long)] at size
    have away := block _ (mem_block.mpr ⟨long, rfl⟩) _ (List.mem_append_right _ (.head _))
    clear valid block apart
    generalize c.output.scriptPubKey.code.val = bytes at *
    obtain ⟨big, other, limit⟩ := long_size long (script_room away stack.write.1 wrap) size
    have first := first_byte spells (by omega)
    have byte : readLE out d 1 = readLE m d 1 := by rv_fact
    clear size
    generalize BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (r 12 + 36#64) 4)) = n at *
    rv_run code' 80
    rw [ite_eq_left (show 28 < n.toNat from big)]
    rv_run code' 80
    rw [ite_eq_right other]
    rv_run code' 80
    by_cases op : bytes.head? = .some 0x6a
    · have byte := first.mpr op
      have spend : ¬c.isSpendable = true := fun yes => (iff.mp yes).1 op
      rw [ite_eq_left byte]
      exact ends _ (by rv_fact) (by rv_keeps) _ (by rw [ite_eq_right spend]; rfl)
    · have byte := fun eq => op (first.mp eq)
      rw [ite_eq_right byte]
      rv_run code' 80
      by_cases many : 10000 < bytes.length
      · have spend : ¬c.isSpendable = true := fun yes => absurd (iff.mp yes).2 (by omega)
        rw [ite_eq_left (show 10000 < BitVec.toNat _ from limit.mpr many)]
        exact ends _ (by rv_fact) (by rv_keeps) _ (by rw [ite_eq_right spend]; rfl)
      · have spend : c.isSpendable = true := iff.mpr ⟨op, by omega⟩
        rw [ite_eq_right (show ¬10000 < BitVec.toNat _ from fun lt => many (limit.mp lt))]
        rv_run code' 80
        exact ends _ (by rv_fact) (by rv_keeps) _ (by rw [ite_eq_left spend]; rfl)

end BtcLean.Impl.ISA.RV64.Chain
