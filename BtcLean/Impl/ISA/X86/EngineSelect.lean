import BtcLean.Impl.ISA.X86.EngineStacks
import BtcLean.Impl.ISA.RV64.EngineSelect

/-!
  # The x86-64 constructor's initial script

  The conditional move selects an offset into a two-element array.
  Six vector stores clear the tokenizer, with an eight-byte overlap
  between the last two. The constructor then installs the chosen slice.

  Checked claims:
  * An empty unlocking script selects the locking script.
  * Otherwise the tokenizer receives the unlocking script.
  * The stores clear the 88-byte tokenizer and install its slice and
    initial opcode ordinal before the transaction copy.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt clear_adjacent tokenFields withObject)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {sp fs vm pair script len cap main alt index a : Word} {s : State} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The constructor holds a pointer to the tokenizer, the selected
script header and a zero vector ready for the first store. -/
def Selected (m : Memory) (sp fs g vm data len cap : Word) (s : State) : Prop :=
  s.pc = btcdAMD64NewEngineBase + 1885 ∧ s.regs 4 = sp + 8 ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  s.regs 3 = vm ∧ s.regs 6 = vm + 176 ∧ s.regs 9 = data ∧ s.regs 10 = len ∧
  s.regs 2 = cap ∧ s.mem = m

/-- For either in-range index the conditional move selects the
corresponding header and the disabled write barrier is bypassed. -/
theorem selectHeader (env : Setup p live sp m)
    (engine : Allocated p live sp vm 440)
    (array : Allocated p (withObject live vm 440) sp pair 48)
    (slot : readLE m (sp + 176#64) 8 = pair) (idx : readLE m (vm + 152) 8 = index)
    (bound : index = 0 ∨ index = 1)
    (slice : SliceAt m (pair + index * 24) script len cap)
    (stack : r 4 = sp + 8) (bp : r 5 = sp + 192) (lo : r 46 = 0) (hi : r 47 = 0)
    (ptr : r 3 = vm) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1724, r, f, m, fs⟩
      (Selected m sp fs (r 14) vm script len cap) := by
  have mapped := env.engine.1
  have ex := env.engine.2.1
  have obj : UserSpan p.readable vm 440 := engine.1.2.1
  have both : UserSpan p.readable pair 48 := array.1.2.1
  have read : UserSpan p.readable (pair + index * 24) 24 := by
    rcases bound with rfl | rfl
    · simpa using both.field 0 24 (by decide)
    simpa using both.field 24 24 (by decide)
  x86_block mapped
  simp only [zeroAdd, ptr]
  refine ⟨Spend.xSlot obj (by decide), ?_⟩
  erw [idx, ite_eq_right (by rcases bound with rfl | rfl <;> decide)]
  x86_block mapped
  have flag : btcdAMD64NewEngineBase + 8690512#64 = btcdAMD64Barrier := by decide
  rcases bound with rfl | rfl
  all_goals first | rw [ite_eq_right (by decide)] | rw [ite_eq_left (by decide)]
  all_goals
    simp only [put, Nat.reduceEqDiff, ↓reduceIte, stack, slot, ptr, BitVec.add_assoc,
      BitVec.ofNat_eq_ofNat, BitVec.zero_add, BitVec.add_zero, BitVec.reduceAdd, flag,
      env.disabled, BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le,
      BitVec.setWidth_ofNat_of_le_of_lt, Nat.reduceLeDiff, Nat.reducePow, Nat.ofNat_pos,
      Nat.reduceLT, BEq.rfl, BitVec.ofInt_ofNat, true_and]
    refine ⟨Spend.xSlot env.read (by decide), ?_, ?_, ?_, env.flag, ?_, _, .refl, ?_⟩
    · simpa [BitVec.add_assoc] using read.field 0 8 (by decide)
    · simpa [BitVec.add_assoc] using read.field 8 8 (by decide)
    · simpa [BitVec.add_assoc] using read.field 16 8 (by decide)
    · dsimp only
      decide
    · simpa [put, Selected, SliceAt, BitVec.add_assoc, bp, lo, hi, ptr, stack] using slice

/-- A model with the selected starting index supplies the corresponding
script header for tokenizer initialization. -/
theorem AtTokenizerWith.select {model : Memory}
    (h : AtTokenizerWith model p live sp fs vm pair m r script len cap main alt s)
    (index : readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0))
    (env : Setup p live sp m) :
    CheckedArrives p s (Selected s.mem sp fs (r 14) vm (if len = 0 then r 0 else script)
      (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap)) := by
  obtain ⟨pc, top, bp, thread, seg, lo, hi, ptr, _, _, data⟩ := h
  have bound : (if len = 0 then (1 : Word) else 0) = 0 ∨
      (if len = 0 then (1 : Word) else 0) = 1 := by split <;> simp
  rw [← thread]
  obtain ⟨addr, rs, flags, heap, tls⟩ := s
  dsimp only at pc seg
  subst addr tls
  refine selectHeader (env.after data.kept) data.engine data.array data.pairSlot index
    bound ?_ top bp lo hi ptr
  split
  · simpa using data.locking
  simpa using data.unlocking

/-- The engine starts with the locking script exactly when the
selected unlocking script is empty. -/
theorem AtTokenizer.select (h : AtTokenizer p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) :
    CheckedArrives p s (Selected s.mem sp fs (r 14) vm (if len = 0 then r 0 else script)
      (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap)) :=
  AtTokenizerWith.select h h.headers.2.1 env

private theorem clearFrame {n : Nat} (fits : n ≤ 88) :
    Framed m (storeLE n m a 0) a 88 :=
  fun _ _ h => DisjointRead.read_store (fun j hj => fits.trans (h j hj)) _ _

local macro "continueVector " mapped:ident safe:ident : tactic =>
  `(tactic|
    (apply continueWrite $mapped $safe
     · exact clearFrame (by decide)
     intro current kept
     x86_block current))

/-- The six vector stores clear all 88 bytes. The last store
overwrites eight bytes already cleared by the fifth. -/
theorem clearTokenizer (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead a 88 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable a 88) (ptr : r 6 = a)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1885, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1914 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = storeLE 88 m a 0) := by
  x86_block mapped
  simp only [zeroAdd, addZero, ptr, lo, hi]
  refine ⟨by simpa using write.field 0 16 (by decide), ?_⟩
  erw [clear_adjacent _ a 8 8 (by decide)]
  iterate 4
    continueVector mapped safe
    simp only [zeroAdd, ptr, lo, hi, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    erw [clear_adjacent _ a _ 8 (by decide), clear_adjacent _ a _ 8 (by decide)]
  continueVector mapped safe
  simp only [zeroAdd, ptr, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have same : storeLE 8 (storeLE 80 m a 0) (a + 72) 0 = storeLE 80 m a 0 := by
    have prev : storeLE 8 (storeLE 72 m a 0) (a + 72) 0 = storeLE 80 m a 0 :=
      clear_adjacent m a 72 8 (by decide)
    rw [← prev]
    exact BtcLean.Impl.Btcd.RiscV.store64_twice ..
  erw [same, clear_adjacent _ a 80 8 (by decide)]
  exact ⟨by change (btcdAMD64NewEngineBase + 1914).toNat < 2 ^ 47; decide,
    _, .refl, rfl, rfl, rfl, rfl⟩

/-- With the barrier disabled the linked field stores install the
selected header and initial opcode ordinal, then reach the transaction copy. -/
theorem fillTokenizer (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead vm 440 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (flag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (write : UserSpan p.writable vm 440) (engine : r 3 = vm) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1914, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 2005 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 3 = vm ∧ t.regs 2 = vm + 8 ∧ t.mem = tokenFields m vm (r 9) (r 10) (r 2)) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  x86_block mapped
  iterate 4
    simp only [zeroAdd, engine]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_engine_store mapped safe
  rename_i image both
  refine ⟨barrier, ?_⟩
  erw [both _ _ flag, disabled]
  rw [ite_eq_left (by decide)]
  simp only [zeroAdd, engine]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, engine, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.NewEngine
