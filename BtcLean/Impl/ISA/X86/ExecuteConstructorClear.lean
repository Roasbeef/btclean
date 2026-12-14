import BtcLean.Impl.ISA.X86.ExecuteConstructorZero

/-!
  # The two x86-64 constructor result clears

  Checked claims:
  * The success and failure branches use identical clear loops.
  * Each iteration writes an exact group of eight zero words before
    the two final vector stores.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private def patternCode := isa_region btcdAMD64NewBaseSigVerifier 316 36

/-- Both branches use these same 36 bytes of linked code. -/
def resultCodeBytes := patternCode.val

/-- The complete loops, including the two tail stores, are identical. -/
theorem resultCodeBytes_eq :
    resultCodeBytes = ISA.region btcdAMD64NewBaseSigVerifier 316 36 ∧
    resultCodeBytes = ISA.region btcdAMD64NewBaseSigVerifier 374 36 :=
  ⟨patternCode.property, (isa_region btcdAMD64NewBaseSigVerifier 374 36).property⟩

variable {site : Word}

/-- The clears retain the caller, the local result pointer, zero
vector and the complete error pair. -/
def ResultRegs (r q : Nat → Word) : Prop :=
  q 4 = r 4 ∧ q 5 = r 5 ∧ q 14 = r 14 ∧ q 46 = r 46 ∧ q 47 = r 47 ∧
  q 11 = r 11 ∧ q 0 = r 0 ∧ q 3 = r 3

/-- The retained registers agree across consecutive iterations. -/
theorem ResultRegs.trans {q u : Nat → Word} (a : ResultRegs r q)
    (b : ResultRegs q u) : ResultRegs r u := by
  obtain ⟨r4, r5, r14, r46, r47, r11, r0, r3⟩ := a
  simpa only [ResultRegs, r4, r5, r14, r46, r47, r11, r0, r3] using b

private theorem resultMapped {n : Nat} (mapped : Mapped site resultCodeBytes m)
    (safe : DisjointRead sp n site resultCodeBytes.size) (off : Nat) (fit : off + 16 ≤ n) :
    Mapped site resultCodeBytes (clearPair m sp off) :=
  (mapped.afterStore 8 0 (safe.storeField off 8 (by omega))).afterStore
    8 0 (safe.storeField (off + 8) 8 (by omega))

/-- Each pass of the clear loop performs four vector stores,
advances the destination and tests the decremented counter. -/
theorem zeroResultGroup (mapped : Mapped site resultCodeBytes m)
    (ex : UserSpan p.executable site resultCodeBytes.size)
    (write : UserSpan p.writable sp 64) (dest : r 1 = sp)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (i : Nat) (below : i < 4) (count : r 2 = word (4 - i)) :
    CheckedArrives p ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 < 4 then site else site + 27) ∧
      ResultRegs r t.regs ∧ t.fsBase = fs ∧ t.regs 1 = sp + 64 ∧
      t.regs 2 = word (4 - (i + 1)) ∧ t.mem = blankObject m sp 8) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, dest, lo, hi]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map1 := resultMapped mapped safe 0 (by decide)
  x86_block map1
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map2 := resultMapped map1 safe 16 (by decide)
  x86_block map2
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map3 := resultMapped map2 safe 32 (by decide)
  x86_block map3
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map4 := resultMapped map3 safe 48 (by decide)
  x86_block map4
  simp only [dest, count]
  refine ⟨?_, _, .refl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
  · dsimp only
    split
    · exact (ex.2 0 (by decide)).1
    exact (ex.2 27 (by decide)).1
  · interval_cases i <;> first | rfl | exact BitVec.add_zero site
  · interval_cases i <;> rfl
  rfl

/-- The two final vector stores stay in the last 32 bytes and preserve
the incoming registers at the instruction following either clear. -/
theorem zeroResultEnd (mapped : Mapped site resultCodeBytes m)
    (ex : UserSpan p.executable site resultCodeBytes.size)
    (resume : (site + 36).toNat < 2 ^ 47)
    (write : UserSpan p.writable sp 32) (dest : r 1 = sp)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨site + 27, r, f, m, fs⟩ (fun t =>
      t.pc = site + 36 ∧ t.regs = r ∧ t.fsBase = fs ∧ t.mem = blankObject m sp 4) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, dest, lo, hi]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have left := resultMapped mapped safe 0 (by decide)
  x86_block left
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), resume, _, .refl, rfl, rfl, rfl, ?_⟩
  rfl

end BtcLean.Impl.ISA.X86.Execute
