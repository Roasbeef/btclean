import BtcLean.Impl.ISA.X86.ExecuteCheckSigLegacy
import BtcLean.Impl.ISA.X86.ExecuteRipemdClear
import BtcLean.Impl.ISA.RegionLiteral

/-!
  # Both x86-64 CHECKSIG object clears

  Checked claims:
  * The two linked loops contain the same 37 bytes.
  * One checked iteration advances by 64 bytes and preserves its inputs.
  * Two final stores cover the last 32 bytes of either destination.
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

private def loop := isa_region btcdAMD64OpcodeCheckSig 475 37

/-- Both clears use the same 37-byte loop and tail. -/
def verifierCode := loop.val

/-- The two regions of the pinned opcode agree byte for byte. -/
theorem verifierCode_eq :
    verifierCode = ISA.region btcdAMD64OpcodeCheckSig 475 37 ∧
    verifierCode = ISA.region btcdAMD64OpcodeCheckSig 1935 37 :=
  ⟨loop.property, (isa_region btcdAMD64OpcodeCheckSig 1935 37).property⟩

/-- The clear loops preserve all three input words, Go thread,
engine, stack and frame pointers and the two halves of XMM15. -/
def SignatureRegs (r q : Nat → Word) : Prop :=
  q 4 = r 4 ∧ q 5 = r 5 ∧ q 14 = r 14 ∧ q 46 = r 46 ∧ q 47 = r 47 ∧
  q 9 = r 9 ∧ q 0 = r 0 ∧ q 3 = r 3 ∧ q 1 = r 1

/-- The register equalities compose across clear loops. -/
theorem SignatureRegs.trans {q u : Nat → Word} (a : SignatureRegs r q)
    (b : SignatureRegs q u) : SignatureRegs r u := by
  obtain ⟨r4, r5, r14, r46, r47, r9, r0, r3, r1⟩ := a
  simpa only [SignatureRegs, r4, r5, r14, r46, r47, r9, r0, r3, r1] using b

variable {site : Word}

private theorem clearMapped {n : Nat} (mapped : Mapped site verifierCode m)
    (safe : DisjointRead sp n site verifierCode.size) (off : Nat) (fit : off + 16 ≤ n) :
    Mapped site verifierCode (clearPair m sp off) :=
  (mapped.afterStore 8 0 (safe.storeField off 8 (by omega))).afterStore
    8 0 (safe.storeField (off + 8) 8 (by omega))

/-- The verifier loop retains both input slices and the engine. -/
def VerifierRegs (r q : Nat → Word) : Prop :=
  SignatureRegs r q ∧ q 7 = r 7 ∧ q 6 = r 6 ∧ q 8 = r 8

/-- Consecutive iterations preserve both slices. -/
theorem VerifierRegs.trans {q u : Nat → Word} (a : VerifierRegs r q)
    (b : VerifierRegs q u) : VerifierRegs r u :=
  ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

/-- Each pass of the clear loop performs four vector stores,
advances the destination and tests the decremented counter. -/
theorem clearVerifierGroup (mapped : Mapped site verifierCode m)
    (ex : UserSpan p.executable site verifierCode.size)
    (write : UserSpan p.writable sp 64) (dest : r 2 = sp)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (i : Nat) (below : i < 4) (count : r 10 = word (4 - i)) :
    CheckedArrives p ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 < 4 then site else site + 28) ∧
      VerifierRegs r t.regs ∧ t.fsBase = fs ∧ t.regs 2 = sp + 64 ∧
      t.regs 10 = word (4 - (i + 1)) ∧ Framed m t.mem sp 64) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, dest, lo, hi]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map1 := clearMapped mapped safe 0 (by decide)
  x86_block map1
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map2 := clearMapped map1 safe 16 (by decide)
  x86_block map2
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map3 := clearMapped map2 safe 32 (by decide)
  x86_block map3
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map4 := clearMapped map3 safe 48 (by decide)
  x86_block map4
  simp only [dest, count]
  refine ⟨?_, _, .refl, ?_, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
  · dsimp only
    split
    · exact (ex.2 0 (by decide)).1
    exact (ex.2 28 (by decide)).1
  · interval_cases i <;> first | rfl | exact BitVec.add_zero site
  · interval_cases i <;> rfl
  iterate 8 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Each pass of the clear loop performs four vector stores,
advances the destination and tests the decremented counter. -/
theorem clearGroup (mapped : Mapped site verifierCode m)
    (ex : UserSpan p.executable site verifierCode.size)
    (write : UserSpan p.writable sp 64) (dest : r 2 = sp)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (i : Nat) (below : i < 4) (count : r 10 = word (4 - i)) :
    CheckedArrives p ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 < 4 then site else site + 28) ∧
      SignatureRegs r t.regs ∧ t.fsBase = fs ∧ t.regs 2 = sp + 64 ∧
      t.regs 10 = word (4 - (i + 1)) ∧ Framed m t.mem sp 64) := by
  obtain ⟨e, t, run, pc, regs, tls, ptr, counter, frame⟩ :=
    clearVerifierGroup (f := f) (fs := fs) mapped ex write dest lo hi i below count
  exact ⟨e, t, run, pc, regs.1, tls, ptr, counter, frame⟩

/-- The two final vector stores stay in the last 32 bytes and preserve
the incoming registers at the instruction following either clear. -/
theorem clearEnd (mapped : Mapped site verifierCode m)
    (ex : UserSpan p.executable site verifierCode.size)
    (resume : (site + 37).toNat < 2 ^ 47)
    (write : UserSpan p.writable sp 32) (dest : r 2 = sp)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨site + 28, r, f, m, fs⟩ (fun t =>
      t.pc = site + 37 ∧ t.regs = r ∧ t.fsBase = fs ∧ Framed m t.mem sp 32) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, dest, lo, hi]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have left := clearMapped mapped safe 0 (by decide)
  x86_block left
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), resume, _, .refl, rfl, rfl, rfl, ?_⟩
  iterate 4 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.Execute
