import BtcLean.Impl.ISA.X86.ParseWidthOne

/-!
  # Resuming the x86-64 constructor after parsing

  A nil error continues the two-element loop. The constructor reloads
  the cursor, index and original slice values from the frame. The first
  return advances to the locking script and the second leaves the loop.

  Checked claims:
  * A successful parse increments the saved cursor by 24 and index by one.
  * Index two reaches the script assignment with the array pointer and
    the unlocking script length available.
  * The loop slots, caller arguments and return link survive parsing.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp cursor pair len index fs : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- A successful parser call advances to the next header, increasing
the loop index and reloading the array base and scriptSig length. -/
theorem advanceParse (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 296)
    (stack : r 4 = sp + 8) (ok : r 0 = 0)
    (current : readLE m (sp + 168) 8 = cursor)
    (count : readLE m (sp + 104) 8 = index)
    (length : readLE m (sp + 72) 8 = len)
    (array : readLE m (sp + 176) 8 = pair) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1212, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1159 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 1 = len ∧ t.regs 0 = cursor + 24 ∧ t.regs 3 = index + 1 ∧
      t.regs 11 = pair ∧ t.mem = m) := by
  x86_block mapped
  rw [ok, ite_eq_left (by decide)]
  x86_block mapped 1159
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 9 refine ⟨Spend.xSlot read (by decide), ?_⟩
  refine ⟨?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, length, ?_, ?_, array, rfl⟩
  · dsimp only
    decide
  · exact congrArg (· + 24) current
  · exact congrArg (· + 1) count

/-- Once the index is two, the loop branches to the script assignment
without changing any general-purpose register. -/
theorem exitParse (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (done : r 3 = 2) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1159, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 1316 ∧ t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  rw [done, ite_eq_left (by decide)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The nested parser reserves 232 bytes below the pushed link. -/
def child (sp : Word) : Word := sp + (-232)

/-- The parser's incoming stack points at the constructor's pushed link. -/
theorem child_top (sp : Word) : child sp + 232 = sp := by
  unfold child
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

/-- These reads miss the constructor, parser and nested tokenizer writes. -/
def Clear (sp a : Word) (n : Nat) : Prop :=
  DisjointRead sp 296 a n ∧ DisjointRead (child sp) 256 a n ∧
    Apart (child sp - 8) a n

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
    unfold child
    rw [BitVec.sub_eq_add_neg (sp + -232) 8, BitVec.add_assoc sp (-232) (-8),
      BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm sp,
      BitVec.add_sub_cancel, BitVec.toNat_sub]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceNeg,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    omega

/-- The loop step preserves reads outside the three active stack regions. -/
theorem AfterParse.read (h : AfterParse sp cursor i m out) (away : Clear sp a j) :
    readLE out a j = readLE m a j :=
  (h.2 _ _ away.2.1 away.2.2).trans (saveIteration_framed _ _ _ _ _ _ away.1)

/-- The pushed link remains available after the parser returns. -/
theorem AfterParse.link (h : AfterParse sp cursor i m out) :
    readLE out sp 8 = btcdAMD64NewEngineBase + 1212 := by
  have link := h.1
  rw [child_top] at link
  apply link.trans
  unfold saveIteration
  rw [show sp + 0 = sp from BitVec.add_zero _]
  exact Scan.read_eight ..

/-- The two loop stores and the pushed link miss the saved
arguments and the original caller's return address. -/
theorem AfterParse.spills {orig : Memory} {script cap : Word}
    (h : AfterParse sp cursor i m out) (saved : Spills orig m sp r script len cap) :
    Spills orig out sp r script len cap := by
  constructor <;>
    simp (disch := decide) only [AfterParse.slot h, saveIteration, DisjointRead.read_field]
  exacts [saved.length, saved.capacity, saved.ptr, saved.bp, saved.link, saved.itab,
    saved.fetcher, saved.pk, saved.pkLength, saved.pkCap, saved.tx, saved.index, saved.flags,
    saved.sigCache, saved.hashCache, saved.amount]

/-- The parser preserves the saved array pointer and engine pointer. -/
theorem AfterParse.pointers {vm : Word} (h : AfterParse sp cursor i m out)
    (saved : readLE m (sp + 176) 8 = pair) (engine : readLE m (sp + 184) 8 = vm) :
    readLE out (sp + 176) 8 = pair ∧ readLE out (sp + 184) 8 = vm := by
  simp (disch := decide) only [AfterParse.slot h, saveIteration, DisjointRead.read_field]
  exact ⟨saved, engine⟩

/-- Both loop variables survive parsing in their newly saved slots. -/
theorem AfterParse.iteration (h : AfterParse sp cursor i m out) :
    readLE out (sp + 168) 8 = cursor ∧ readLE out (sp + 104) 8 = word i := by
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

end BtcLean.Impl.ISA.X86.NewEngine
