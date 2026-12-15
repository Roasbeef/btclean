import BtcLean.Impl.ISA.X86.ExecuteConstructorStep

/-!
  # The x86-64 CHECKSIG verifier copy loop

  Checked claims:
  * Each site has the same 69 linked bytes.
  * One iteration reads and copies 64 bytes from the measured
    source and branches using the decremented count.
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

variable {src dst site : Word}

private def objectSite := isa_region btcdAMD64OpcodeCheckSig 2027 69

/-- The exact shared instruction bytes for both object copies. -/
def objectCode := objectSite.val

/-- Both sites use the same four vector transfers, branch and two-pair tail. -/
theorem objectCode_eq :
    objectCode = ISA.region btcdAMD64OpcodeCheckSig 2027 69 ∧
    objectCode = ISA.region btcdAMD64OpcodeCheckSig 2118 69 :=
  ⟨objectSite.property, (isa_region btcdAMD64OpcodeCheckSig 2118 69).property⟩

/-- Each pass retains the stack, saved frame pointer, thread,
zero vector and returned interface pair. -/
def ObjectRegs (r q : Nat → Word) : Prop :=
  q 4 = r 4 ∧ q 5 = r 5 ∧ q 14 = r 14 ∧ q 46 = r 46 ∧ q 47 = r 47 ∧
  q 0 = r 0 ∧ q 3 = r 3

/-- The preserved registers agree across consecutive steps. -/
theorem ObjectRegs.trans {q u : Nat → Word} (a : ObjectRegs r q)
    (b : ObjectRegs q u) : ObjectRegs r u := by
  obtain ⟨r4, r5, r14, r46, r47, r0, r3⟩ := a
  simpa only [ObjectRegs, r4, r5, r14, r46, r47, r0, r3] using b

/-- The four vector transfers move 64 bytes and decrement the actual
loop count while preserving both error words. -/
theorem objectGroup (mapped : Mapped site objectCode m)
    (ex : UserSpan p.executable site objectCode.size)
    (read : UserSpan p.readable src 64) (write : UserSpan p.writable dst 64)
    (apart : DisjointRead dst 64 src 64) (fromPtr : r 10 = src) (toPtr : r 2 = dst)
    (i : Nat) (below : i < 4) (count : r 11 = word (4 - i)) :
    CheckedArrives p ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 < 4 then site else site + 51) ∧
      ObjectRegs r t.regs ∧ t.fsBase = fs ∧ t.regs 10 = src + 64 ∧
      t.regs 2 = dst + 64 ∧ t.regs 11 = word (4 - (i + 1)) ∧
      t.mem = copyFields m src dst 8) := by
  have safe := missesText write ex
  have img : Mapped site objectCode (copyFields m src dst 0) := mapped
  iterate 4
    x86_block img
    simp only [zeroAdd, fromPtr, toPtr, BitVec.reduceAdd]
    apply copyRangeStep (k := 8) img safe apart read write (by decide) (by decide) (by decide)
      (copyFields_span _ _ _ _ _ (by decide) (by decide))
    intro img
  x86_block img
  simp only [count, fromPtr, toPtr]
  refine ⟨?_, _, .refl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_, rfl⟩
  · dsimp only
    split
    · exact (ex.2 0 (by decide)).1
    exact (ex.2 51 (by decide)).1
  · interval_cases i <;> first | rfl | exact BitVec.add_zero site
  interval_cases i <;> rfl

end BtcLean.Impl.ISA.X86.Execute
