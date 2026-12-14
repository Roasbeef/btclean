import BtcLean.Impl.ISA.RV64.EngineStacks

/-!
  # Selecting the tokenizer input in the RV64 constructor

  The constructor checks the current index against the two-element
  array. It scales that index by the slice header width and loads
  the three words from the selected header.

  Checked claims:
  * The selected header is the locking script if the unlocking
    script is empty and the unlocking script otherwise.
  * With the barrier off the code reaches the first tokenizer store.
  * The eleven linked word stores clear the 88-byte tokenizer.
  * The next stores install the slice and initial ordinal before
    the transaction copy.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {sp vm pair script len cap main alt index : Word} {s : State}

/-- The in-engine tokenizer address and selected script slice are
available before the first zero store. -/
def Selected (m : Memory) (sp g vm data len cap : Word) (s : State) : Prop :=
  s.pc = btcdRV64NewEngineBase + 1378 ∧ s.regs 2 = sp ∧ s.regs 27 = g ∧
  s.regs 5 = vm ∧ s.regs 11 = vm + 176 ∧ s.regs 8 = data ∧ s.regs 9 = len ∧
  s.regs 6 = cap ∧ s.mem = m

/-- For either in-range index the linked load sequence selects the
corresponding header and bypasses the disabled write barrier. -/
theorem selectHeader (env : Setup p live sp m)
    (engine : Allocated p live sp vm 440)
    (array : Allocated p (withObject live vm 440) sp pair 48)
    (slot : readLE m (sp + 184) 8 = pair) (idx : readLE m (vm + 152) 8 = index)
    (bound : index = 0 ∨ index = 1)
    (slice : SliceAt m (pair + index * 24) script len cap)
    (stack : r 2 = sp) (ptr : r 5 = vm) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1284, r, m⟩
      (Selected m sp (r 27) vm script len cap) := by
  have mapped := env.engine.1
  have ex := env.engine.2.1
  have read : Span p.readable (pair + index * 24) 24 := by
    rcases bound with rfl | rfl
    · simpa using array.1.2.1.field 0 24 (by decide)
    simpa using array.1.2.1.field 24 24 (by decide)
  have aligned : (pair + index * 24).toNat % 8 = 0 := by
    rcases bound with rfl | rfl
    · simpa using array.2.2.1
    simpa using (Spend.rvSlot (off := 24) (n := 8) array.1.2.1 array.2.2.1
      (by decide) (by decide) (by decide)).1
  rv_block mapped
  rw [ptr]
  refine ⟨Spend.rvSlot engine.1.2.1 engine.2.2.1 (by decide) (by decide) (by decide), ?_⟩
  rw [idx, ite_eq_right (by rcases bound with rfl | rfl <;> decide)]
  rv_block mapped
  refine ⟨env.flag, ?_⟩
  erw [env.disabled]
  simp only [stack, slot, ptr]
  refine ⟨Spend.rvSlot env.read env.aligned (by decide) (by decide) (by decide), ?_⟩
  rw [BitVec.mul_comm 24, ← BitVec.add_assoc (index * 24) pair 8,
    ← BitVec.add_assoc (index * 24) pair 16, BitVec.add_comm (index * 24) pair]
  refine ⟨⟨aligned, by simpa using read.field 0 8 (by decide)⟩, ?_⟩
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  have data : readLE m (pair + index * 24) 8 = script := by simpa using slice.1
  exact ⟨_, .refl, rfl, stack, rfl, ptr, rfl, data, slice.2.1, slice.2.2, rfl⟩

/-- The supplied script index selects the matching live slice header. -/
theorem AtTokenizerWith.select {model : Memory}
    (h : AtTokenizerWith model p live sp vm pair m r script len cap main alt s)
    (index : readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0))
    (env : Setup p live sp m) :
    CheckedArrives p s (Selected s.mem sp (r 27) vm (if len = 0 then r 10 else script)
      (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap)) := by
  obtain ⟨pc, top, thread, ptr, _, _, data⟩ := h
  have bound : (if len = 0 then (1 : Word) else 0) = 0 ∨
      (if len = 0 then (1 : Word) else 0) = 1 := by split <;> simp
  rw [← thread]
  obtain ⟨addr, rs, heap⟩ := s
  dsimp only at pc
  subst addr
  refine selectHeader (env.after data.kept) data.engine data.array data.pairSlot index
    bound ?_ top ptr
  split
  · simpa using data.locking
  simpa using data.unlocking

/-- The engine uses the locking script when the selected unlocking
script is empty, and the original unlocking script otherwise. -/
theorem AtTokenizer.select (h : AtTokenizer p live sp vm pair m r script len cap main alt s)
    (env : Setup p live sp m) :
    CheckedArrives p s (Selected s.mem sp (r 27) vm (if len = 0 then r 10 else script)
      (if len = 0 then r 11 else len) (if len = 0 then r 12 else cap)) :=
  AtTokenizerWith.select h h.headers.2.1 env

private theorem extendClear {a off : Word} {n : Nat} (next : off = BitVec.ofNat 64 n)
    (fits : n + 8 ≤ 2 ^ 64) :
    storeLE 8 (storeLE n m a 0) (a + off) 0 = storeLE (n + 8) m a 0 := by
  rw [next, clear_adjacent _ _ _ _ fits]

/-- The eleven store instructions clear all 88 bytes of the engine's
tokenizer and leave the selected slice registers untouched. -/
theorem clearTokenizer (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable vm 440) (aligned : vm.toNat % 8 = 0)
    (tok : r 11 = vm + 176) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1378, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1422 ∧ t.regs = r ∧
      t.mem = storeLE 88 m (vm + 176) 0) := by
  have span : Span p.writable (vm + 176) 88 := write.field 176 88 (by decide)
  have top := (Spend.rvSlot (off := 176) (n := 8) write aligned
    (by decide) (by decide) (by decide)).1
  rv_block mapped
  simp only [tok, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 10
    apply continueWrite mapped safe
    · exact Framed.write (by decide) (fun _ _ _ => rfl)
    intro image frame
    rv_block image
    simp only [tok, store64]
    refine ⟨Spend.rvSlot span top (by decide) (by decide) (by decide), ?_⟩
    rw [extendClear (by decide) (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- The three slice fields and initial opcode ordinal are installed
after the eleven zero stores. -/
def tokenFields (m : Memory) (vm data len cap : Word) : Memory :=
  storeLE 4 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 176) data)
    (vm + 184) len) (vm + 192) cap) (vm + 208) (-1)

/-- After setting the selected slice and the initial ordinal the
constructor bypasses the transaction write barrier. -/
theorem fillTokenizer (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DisjointRead vm 440 btcdRV64Barrier 4)
    (barrier : DataAccess p.readable btcdRV64Barrier 4) (disabled : readLE m btcdRV64Barrier 4 = 0)
    (write : Span p.writable vm 440) (aligned : vm.toNat % 8 = 0)
    (engine : r 5 = vm) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1422, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1476 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 11 = vm + 8 ∧ t.mem = tokenFields m vm (r 8) (r 9) (r 6)) := by
  have initial : Framed m m vm 440 := fun _ _ _ => rfl
  rv_block mapped
  iterate 4
    simp (config := { failIfUnchanged := false }) only [engine, store64]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_engine_store mapped safe
  rename_i image written
  refine ⟨barrier, ?_⟩
  erw [written _ _ flag, disabled]
  rw [ite_eq_left (by decide)]
  simp only [engine]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.NewEngine
