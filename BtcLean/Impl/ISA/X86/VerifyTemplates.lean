import BtcLean.Impl.ISA.X86.VerifyTruth
import BtcLean.Impl.ISA.X86.VerifyShapes

/-!
  # Template selection in x86-64 VerifyScript

  After testing a true item the verifier initializes a local witness
  program vector and checks the witness and P2SH bits in that order.

  Checked claims:
  * The cleared program has no allocation.
  * The witness mask and saved P2SH bit select the linked helper calls.
  * Each reached call receives the locking script and its return link.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {f : Flags}
  {base sp fs err pk : Word} {enabled p2sh : Bool} {bits : BitVec 32}

private def verdictBytes := isa_region coreAMD64VerifyScript 0 2080

/-- The verifier prefix through the witness miss and P2SH selection. -/
def verdictCode := verdictBytes.val

/-- The verdict prefix is part of the loaded verifier. -/
theorem verdictCode_eq : verdictCode = region coreAMD64VerifyScript 0 2080 :=
  verdictBytes.property

/-- The masked witness bit is saved across both helper calls. -/
def witnessMask (enabled : Bool) : BitVec 32 := if enabled then 2048 else 0

/-- The successful interpreter return stays in R12D until the verifier
has enough information to set the final status. -/
def TemplateArgs (sp err : Word) (r : Nat → Word) : Prop :=
  Live sp err r ∧ r 12 = 1

/-- A temporary vector header and the copy of the masked witness bit. -/
def cleared (m : Memory) (sp : Word) (enabled : Bool) : Memory :=
  storeLE 4 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 2064#64) 0)
    (sp + 2048#64) 0) (sp + 2056#64) 0) (sp + 1904#64) ((witnessMask enabled).zeroExtend 64)

private theorem maskEq (bits : BitVec 32) :
    ((((bits.zeroExtend 64).truncate 32).zeroExtend 64 &&& 2048).truncate 32) = bits &&& 2048 := by
  bv_decide

private theorem lowBits (bits : BitVec 32) : (bits.zeroExtend 64).truncate 32 = bits := by
  bv_decide

private theorem align {off : Word} (aligned : sp.toNat % 16 = 0)
    (even : off.toNat % 16 = 0) : (sp + off).toNat % 16 = 0 := by
  rw [BitVec.toNat_add]
  omega

local macro "templateNorm " args:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$args:term.1.1, $args:term.1.2.1, VectorFrame.zeroAdd, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- The verifier initializes an unallocated witness program and saves
the witness bit. That bit selects the first template to test. -/
theorem clearProgram (mapped : Mapped base verdictCode m)
    (safe : DisjointRead sp 2632 base verdictCode.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (aligned : sp.toNat % 16 = 0) (args : TemplateArgs sp err r)
    (flags : (readLE m (sp + 1960#64) 4).truncate 32 = bits)
    (mask : bits &&& 2048 = witnessMask enabled)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 950, r, f, m, fs⟩ (fun t =>
      t.pc = (if enabled then base + 1791 else base + 998) ∧ t.fsBase = fs ∧
      TemplateArgs sp err t.regs ∧ t.mem = cleared m sp enabled ∧
      (t.regs 0).truncate 32 = bits) := by
  have initial : Framed m m sp 2632 := fun _ _ _ => rfl
  x86_block mapped
  templateNorm args
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  have top := args.1.1
  x86_save mapped safe top write
  templateNorm args
  refine ⟨Spend.xSlot write (by decide), align aligned (by decide), ?_⟩
  apply VectorFrame.resume mapped safe
  · apply Framed.write
    · decide
    apply Framed.write
    · decide
    assumption
  intro now frame
  x86_block now
  templateNorm args
  x86_save mapped safe top write
  rw [flags, maskEq, mask]
  cases enabled
  · rw [ite_eq_right (by decide)]
    refine ⟨(ex.2 998 (by decide +kernel)).1, _, .refl, rfl, rfl, ?_, rfl, lowBits bits⟩
    simpa (config := { decide := true }) only [TemplateArgs, Live, put_apply, ↓reduceIte] using args
  · rw [ite_eq_left (by decide)]
    refine ⟨(ex.2 1791 (by decide +kernel)).1, _, .refl, rfl, rfl, ?_, rfl, lowBits bits⟩
    simpa (config := { decide := true }) only [TemplateArgs, Live, put_apply, ↓reduceIte] using args

private theorem scratch {off val : Word} {n : Nat}
    (lo : 1792 ≤ off.toNat) (hi : off.toNat + n ≤ 1896)
    (prev : Framed m heap (sp + 1792#64) 104) :
    Framed m (storeLE n heap (sp + off) val) (sp + 1792#64) 104 := by
  have eq : sp + off = sp + 1792#64 + (off - 1792#64) := by
    rw [BitVec.add_assoc, BitVec.add_comm 1792#64, BitVec.sub_add_cancel]
  rw [eq]
  apply Framed.write _ prev
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- On the witness path the relative CALL passes the locking script,
local version word and cleared program vector to IsWitnessProgram. -/
theorem invokeWitness (mapped : Mapped base verdictCode m)
    (safe : DisjointRead sp 2632 base verdictCode.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (args : TemplateArgs sp err r) (ptr : readLE m (sp + 1928#64) 8 = pk)
    (target : (base + 0x26c60).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1791, r, f, m, fs⟩ (fun t =>
      t.pc = base + 0x26c60 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 1864 ∧
      t.regs 5 = sp + 2624 ∧ t.regs 15 = err ∧ t.regs 12 = 1 ∧
      t.regs 7 = pk ∧ t.regs 6 = sp + 1980 ∧ t.regs 2 = sp + 2048 ∧
      readLE t.mem (sp + 1864#64) 8 = base + 1827 ∧
      Framed m t.mem (sp + 1792#64) 104) := by
  x86_block mapped
  templateNorm args
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide), ?_⟩
  rw [ptr]
  apply VectorFrame.resume mapped safe
  · exact Framed.write (by decide) (fun _ _ _ => rfl)
  intro current frame
  x86_block current
  templateNorm args
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, rfl, args.1.2.1,
    args.1.2.2, args.2, rfl, rfl, rfl, Scan.read_eight .., ?_⟩
  exact scratch (by decide) (by decide)
    (scratch (by decide) (by decide) (fun _ _ _ => rfl))

/-- Both paths into the P2SH call set the locking script as its only
argument, save the program pointer and push the same link. -/
theorem invokeP2SH (mapped : Mapped base verdictCode m)
    (safe : DisjointRead sp 2632 base verdictCode.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (args : TemplateArgs sp err r) (ptr : readLE m (sp + 1928#64) 8 = pk)
    (target : (base + 0x265a0).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1465, r, f, m, fs⟩ (fun t =>
      t.pc = base + 0x265a0 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 1864 ∧
      t.regs 5 = sp + 2624 ∧ t.regs 15 = err ∧ t.regs 12 = 1 ∧ t.regs 7 = pk ∧
      readLE t.mem (sp + 1864#64) 8 = base + 1491 ∧
      readLE t.mem (sp + 1880#64) 1 = readLE m (sp + 1880#64) 1 ∧
      Framed m t.mem (sp + 1792#64) 104) := by
  x86_block mapped
  templateNorm args
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide), ?_⟩
  rw [ptr]
  apply VectorFrame.resume mapped safe
  · exact Framed.write (by decide) (fun _ _ _ => rfl)
  intro current frame
  x86_block current
  templateNorm args
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, rfl, rfl, rfl, args.1.2.1,
    args.1.2.2, args.2, rfl, Scan.read_eight .., ?_, ?_⟩
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
  · exact scratch (by decide) (by decide)
      (scratch (by decide) (by decide) (fun _ _ _ => rfl))

/-- Without witness verification the P2SH bit decides whether the
verifier calls IsPayToScriptHash or proceeds to the clean stack test. -/
theorem selectP2SH (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (args : TemplateArgs sp err r)
    (slot : (readLE m (sp + 1896#64) 4).truncate 32 = if p2sh then 1 else 0)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 998, r, f, m, fs⟩ (fun t =>
      t.pc = (if p2sh then base + 1458 else base + 1012) ∧ t.fsBase = fs ∧ t.mem = m ∧
      TemplateArgs sp err t.regs ∧ t.regs 0 = r 0) := by
  x86_block mapped
  templateNorm args
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [slot]
  cases p2sh
  · rw [ite_eq_right (by decide)]
    refine ⟨(ex.2 1012 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_, rfl⟩
    exact args
  · rw [ite_eq_left (by decide)]
    refine ⟨(ex.2 1458 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_, rfl⟩
    exact args

/-- Skipping the witness test records a false match byte before the
P2SH call. -/
theorem noWitness (mapped : Mapped base verdictCode m)
    (write : UserSpan p.writable sp 2632) (args : TemplateArgs sp err r)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1458, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1465 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      readLE t.mem (sp + 1880#64) 1 = 0 ∧ Framed m t.mem (sp + 1792#64) 104) := by
  x86_block mapped
  templateNorm args
  refine ⟨Spend.xSlot write (by decide), (ex.2 1465 (by decide +kernel)).1, _, .refl,
    rfl, rfl, args, ?_, scratch (by decide) (by decide) (fun _ _ _ => rfl)⟩
  simp [BtcLean.Impl.Btcd.RiscV.readByte, storeLE]

/-- A negative witness test records the same false byte. When P2SH is
enabled the verifier continues at the common call setup. -/
theorem missedWitness (mapped : Mapped base verdictCode m)
    (safe : DisjointRead sp 2632 base verdictCode.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (args : TemplateArgs sp err r) (no : r 0 = 0)
    (slot : (readLE m (sp + 1896#64) 4).truncate 32 = 1)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1827, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1465 ∧ t.fsBase = fs ∧ TemplateArgs sp err t.regs ∧
      readLE t.mem (sp + 1880#64) 1 = 0 ∧ Framed m t.mem (sp + 1792#64) 104) := by
  x86_block mapped
  templateNorm args
  rw [no]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply VectorFrame.resume mapped safe
  · exact Framed.write (by decide) (fun _ _ _ => rfl)
  intro current frame
  x86_block current
  rw [no, ite_eq_left (by decide)]
  x86_block current
  templateNorm args
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  simp (disch := decide) only [DisjointRead.read_field, slot]
  rw [ite_eq_left (by decide)]
  refine ⟨(ex.2 1465 (by decide +kernel)).1, _, .refl, rfl, rfl, ?_, ?_,
    scratch (by decide) (by decide) (fun _ _ _ => rfl)⟩
  · exact args
  · simp [BtcLean.Impl.Btcd.RiscV.readByte, storeLE]

/-- The cleared header has a null begin pointer and the mask slot
contains exactly the witness bit. -/
theorem cleared_fields (m : Memory) (sp : Word) (enabled : Bool) :
    readLE (cleared m sp enabled) (sp + 2048#64) 8 = 0 ∧
    (readLE (cleared m sp enabled) (sp + 1904#64) 4).truncate 32 = witnessMask enabled := by
  simp (disch := decide) only [cleared, DisjointRead.read_field, Scan.read_eight, readLE_store32,
    lowBits, and_self]

/-- Reads outside the mask word and the program vector survive the
initialization preceding template selection. -/
theorem cleared_read {a : Word} {n : Nat} (mask : DisjointRead (sp + 1904#64) 4 a n)
    (vec : DisjointRead (sp + 2048#64) 24 a n) :
    readLE (cleared m sp enabled) a n = readLE m a n := by
  have second := vec.storeField 8 8 (by decide)
  have third := vec.storeField 16 8 (by decide)
  have first : DisjointRead (sp + 2048#64) 8 a n :=
    fun i hi => le_trans (by decide : 8 ≤ 24) (vec i hi)
  rw [BitVec.add_assoc] at second third
  unfold cleared
  erw [mask.read_store, second.read_store, first.read_store, third.read_store]

/-- Both helpers restore the verifier's stack and live registers. -/
theorem TemplateArgs.restored {regs : Nat → Word}
    (top : r 4 = sp + 1864) (bp : r 5 = sp + 2624)
    (errReg : r 15 = err) (yes : r 12 = 1) (restore : GetOp.Restored r regs) :
    TemplateArgs sp err regs := by
  obtain ⟨rsp, _, rbp, old, _, _, status⟩ := restore
  rw [top, BitVec.add_assoc] at rsp
  exact ⟨⟨rsp, rbp.trans bp, status.trans errReg⟩, old.trans yes⟩

end BtcLean.Impl.ISA.X86.Verify
