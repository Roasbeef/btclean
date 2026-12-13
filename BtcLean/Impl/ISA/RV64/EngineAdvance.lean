import BtcLean.Impl.ISA.RV64.EngineParse
import BtcLean.Impl.ISA.RV64.ParseWidthOne

/-!
  # Resuming the RV64 constructor after parsing

  A nil error continues the two-element loop. The constructor reloads
  the cursor, index and original slice values from the frame. The first
  return advances to the locking script and the second leaves the loop.

  Checked claims:
  * A successful parse increments the saved cursor by 24 and index by one.
  * Index two reaches the script assignment with the array pointer and
    the unlocking script length available.
  * The loop slots, caller arguments and return link survive parsing.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp cursor pair len index : Word}

/-- A successful parser call advances to the next header, increasing
the loop index and reloading the array base and scriptSig length. -/
theorem advanceParse (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (read : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (ok : r 10 = 0)
    (current : readLE m (sp + 176) 8 = cursor)
    (count : readLE m (sp + 104) 8 = index)
    (length : readLE m (sp + 72) 8 = len)
    (array : readLE m (sp + 184) 8 = pair) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 930, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 894 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = len ∧ t.regs 10 = cursor + 24 ∧ t.regs 11 = index + 1 ∧
      t.regs 15 = pair ∧ t.mem = m) := by
  rv_block mapped
  rw [ok, ite_eq_left (by decide)]
  rv_block mapped 894
  simp only [stack]
  iterate 9 refine ⟨Spend.rvSlot read top (by decide) (by decide) (by decide), ?_⟩
  rw [current, count, length, array]
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- With two headers consumed the loop exits to the assignment of
the script slice, whose length and capacity are both two. -/
theorem exitParse (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (done : r 11 = 2) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 894, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 1006 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 5 ∧ t.regs 12 = 2 ∧ t.regs 15 = r 15 ∧ t.mem = m) := by
  rv_block mapped
  rw [done, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The nested parser reserves 224 bytes below the constructor stack. -/
def child (sp : Word) : Word := sp + (-224)

/-- The caller's stack pointer is the top of the parser frame. -/
theorem child_top (sp : Word) : child sp + 224 = sp := by
  unfold child
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

/-- These reads miss the constructor, parser and nested tokenizer writes. -/
def Clear (sp a : Word) (n : Nat) : Prop :=
  DisjointRead sp 296 a n ∧ DisjointRead (child sp) 248 a n ∧
    Apart (Next.frame (child sp)) a n

/-- The parser keeps its caller's slots after the two loop spills. -/
def AfterParse (sp cursor : Word) (i : Nat) (m out : Memory) : Prop :=
  Parse.Preserved (child sp) (saveIteration m sp cursor i) out

variable {i j : Nat} {out : Memory} {off a : Word}

/-- The parser and nested tokenizer cannot write to caller fields at
or above offset 24. -/
theorem AfterParse.slot (h : AfterParse sp cursor i m out)
    (lower : 24 ≤ off.toNat) (upper : off.toNat + j ≤ 296) :
    readLE out (sp + off) j = readLE (saveIteration m sp cursor i) (sp + off) j := by
  apply h.2
  · intro k hk
    unfold child
    rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_sub]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceNeg,
      BitVec.ofNat_eq_ofNat]
    omega
  · intro k hk
    unfold Next.frame child
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm sp,
      BitVec.add_sub_cancel, BitVec.toNat_sub]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceNeg,
      BitVec.ofNat_eq_ofNat]
    omega

/-- The loop step preserves reads outside the three active stack regions. -/
theorem AfterParse.read (h : AfterParse sp cursor i m out) (away : Clear sp a j) :
    readLE out a j = readLE m a j :=
  (h.2 _ _ away.2.1 away.2.2).trans (saveIteration_framed _ _ _ _ _ _ away.1)

/-- The caller's saved return link survives the iteration. -/
theorem AfterParse.link (h : AfterParse sp cursor i m out) :
    readLE out (sp + 0#64) 8 = readLE m (sp + 0#64) 8 := by
  have link := h.1
  rw [child_top] at link
  have same : readLE (saveIteration m sp cursor i) (sp + 0#64) 8 = readLE m (sp + 0#64) 8 := by
    simp (disch := decide) only [saveIteration, DisjointRead.read_field]
  simpa using link.trans (by simpa using same : readLE (saveIteration m sp cursor i) sp 8 =
    readLE m sp 8)

/-- The two loop stores miss every original argument slot. Both
the argument values and caller link survive parsing. -/
theorem AfterParse.spills {script cap : Word} (h : AfterParse sp cursor i m out)
    (saved : Spills m sp r script len cap) : Spills out sp r script len cap := by
  constructor
  · exact h.link.trans saved.link
  all_goals
    simp (disch := decide) only [AfterParse.slot h, saveIteration, DisjointRead.read_field]
  exacts [saved.length, saved.capacity, saved.offset, saved.ptr, saved.pk,
    saved.pkLength, saved.pkCap, saved.tx, saved.index, saved.flags, saved.sigCache,
    saved.hashCache, saved.amount, saved.itab, saved.fetcher]

/-- The parser preserves the saved array pointer and engine pointer. -/
theorem AfterParse.pointers {vm : Word} (h : AfterParse sp cursor i m out)
    (saved : readLE m (sp + 184) 8 = pair) (engine : readLE m (sp + 192) 8 = vm) :
    readLE out (sp + 184) 8 = pair ∧ readLE out (sp + 192) 8 = vm := by
  simp (disch := decide) only [AfterParse.slot h, saveIteration, DisjointRead.read_field]
  exact ⟨saved, engine⟩

/-- Both loop variables survive parsing in their newly saved slots. -/
theorem AfterParse.iteration (h : AfterParse sp cursor i m out) :
    readLE out (sp + 176) 8 = cursor ∧ readLE out (sp + 104) 8 = word i := by
  simp (disch := decide) only [AfterParse.slot h, saveIteration, DisjointRead.read_field,
    Scan.read_eight]
  trivial

/-- Any field of a separated read range also misses all three frames. -/
theorem Clear.field {n : Nat} (outside : Clear sp a n) (fits : off.toNat + j ≤ n) :
    Clear sp (a + off) j := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using outside.1.field off.toNat j fits
  · simpa using outside.2.1.field off.toNat j fits
  · simpa using outside.2.2.field off.toNat j fits

/-- An untouched array element retains its three original words. -/
theorem AfterParse.slice {data cap : Word} (h : AfterParse sp cursor i m out)
    (outside : Clear sp a 24) (slice : SliceAt m a data len cap) :
    SliceAt out a data len cap :=
  ⟨(h.read (outside.field (by decide))).trans slice.1,
    (h.read (outside.field (by decide))).trans slice.2.1,
    (h.read (outside.field (by decide))).trans slice.2.2⟩

/-- A live engine separate from the nested frames retains every byte. -/
theorem AfterParse.engine (h : AfterParse sp cursor i m out)
    (outside : Clear sp a 440) (init : Initialized m a r) :
    Initialized out a r :=
  init.after (fun _ _ fits => h.read (outside.field fits))

end BtcLean.Impl.ISA.RV64.NewEngine
