import BtcLean.Impl.ISA.X86.VerifyTemplateCalls

/-!
  # The x86-64 witness decision after a positive stack test

  Neither short-script predicate matches. With CLEANSTACK off, the
  remaining question is whether the caller supplied an unexpected
  witness. Only the two vector cursors are needed to answer it.

  Checked claims:
  * Both the direct legacy path and the P2SH miss select the success path
    when witness checking is disabled.
  * With witness checking enabled, a nonempty witness selects the
    unexpected-witness branch and an empty one selects the success path.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {f : Flags}
  {base sp fs err first last ptr : Word} {enabled empty : Bool}

/-- Equality of the two witness cursors represents emptiness. -/
def WitnessView (p : Permissions) (m : Memory) (ptr : Word) (empty : Bool) : Prop :=
  UserSpan p.readable ptr 16 ∧ (readLE m (ptr + 8) 8 == readLE m ptr 8) = empty

/-- For a represented vector of 24-byte items, the verifier's cursor
comparison tests exactly whether the list of witness items is empty. -/
theorem witnessView {items : List (List UInt8)}
    (read : UserSpan p.readable ptr 16) (start : readLE m ptr 8 = first)
    (stop : readLE m (ptr + 8) 8 = first + BitVec.ofNat 64 (24 * items.length))
    (fits : first.toNat + 24 * items.length < 2 ^ 64) :
    WitnessView p m ptr items.isEmpty := by
  refine ⟨read, ?_⟩
  rw [start, stop, Bool.eq_iff_iff, beq_iff_eq, List.isEmpty_iff_length_eq_zero]
  have size : 24 * items.length < 2 ^ 64 := by omega
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt fits]
  omega

/-- Reads of the two cursors suffice to preserve the witness view. -/
theorem WitnessView.after (view : WitnessView p m ptr empty)
    (same : ∀ i : Nat, i + 8 ≤ 16 →
      readLE heap (ptr + BitVec.ofNat 64 i) 8 = readLE m (ptr + BitVec.ofNat 64 i) 8) :
    WitnessView p heap ptr empty := by
  have first : readLE heap ptr 8 = readLE m ptr 8 := by simpa using same 0 (by decide)
  have last : readLE heap (ptr + 8) 8 = readLE m (ptr + 8) 8 := same 8 (by decide)
  exact ⟨view.1, by rw [last, first, view.2]⟩

/-- The status path receives the main stack boundaries in RAX and RDX.
The execution to this branch changes no memory. -/
def Decision (base sp fs err first last : Word) (m : Memory) (ok : Bool) (t : State) : Prop :=
  t.pc = (if ok then base + 1035 else base + 1576) ∧ t.mem = m ∧ t.fsBase = fs ∧
  TemplateArgs sp err t.regs ∧ t.regs 0 = first ∧ t.regs 2 = last

local macro "normArgs " args:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$args:term.1.2.1, VectorFrame.zeroAdd, VectorFrame.addZero,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

private theorem cleanHigh (x : Word) (clean : x.truncate 32 &&& 256 = 0) :
    ((x >>> 8).truncate 8 &&& 1) = 0 := by
  bv_decide

private theorem cleanLow (x : Word) (clean : x.truncate 32 &&& 256 = 0) :
    (x &&& 256).truncate 32 = 0 := by
  bv_decide

/-- With both template flags off and CLEANSTACK clear, the direct
legacy branch reloads the main stack and selects success. -/
theorem plain (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (args : TemplateArgs sp err r)
    (clean : (r 0).truncate 32 &&& 256 = 0)
    (start : readLE m (sp + 1984#64) 8 = first) (stop : readLE m (sp + 1992#64) 8 = last)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1012, r, f, m, fs⟩ (Decision base sp fs err first last m true) := by
  x86_block mapped
  rw [cleanHigh _ clean, ite_eq_right (by decide)]
  x86_block mapped 1035
  normArgs args
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [start, stop]
  exact ⟨(ex.2 1035 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, args, rfl, rfl⟩

/-- After the witness and P2SH misses, only a nonempty witness
selects the unexpected-witness branch. -/
theorem inspectWitness (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (args : TemplateArgs sp err r)
    (start : r 0 = first) (stop : r 2 = last) (miss : readLE m (sp + 1880#64) 1 = 0)
    (slot : readLE m (sp + 1952#64) 8 = ptr) (view : WitnessView p m ptr empty)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1543, r, f, m, fs⟩
      (Decision base sp fs err first last m empty) := by
  x86_block mapped
  normArgs args
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [miss, ite_eq_right (by decide)]
  x86_block mapped
  normArgs args
  rw [slot, view.2]
  have one : UserSpan p.readable ptr 8 := by simpa using view.1.field 0 8 (by decide)
  refine ⟨Spend.xSlot access (by decide), one, view.1.field 8 8 (by decide), ?_⟩
  have check : (if empty then base + 1035 else base + 1576).toNat < 2 ^ 47 := by
    split
    · exact (ex.2 1035 (by decide +kernel)).1
    · exact (ex.2 1576 (by decide +kernel)).1
  exact ⟨check, _, .refl, rfl, rfl, rfl, args, start, stop⟩

/-- The P2SH miss with CLEANSTACK clear checks the saved mask and
only reads the witness if its flag is set. -/
theorem afterP2SH (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (args : TemplateArgs sp err r)
    (no : r 0 = 0) (clean : (readLE m (sp + 1960#64) 4).truncate 32 &&& 256 = 0)
    (start : readLE m (sp + 1984#64) 8 = first) (stop : readLE m (sp + 1992#64) 8 = last)
    (mask : (readLE m (sp + 1904#64) 4).truncate 32 = witnessMask enabled)
    (miss : readLE m (sp + 1880#64) 1 = 0) (slot : readLE m (sp + 1952#64) 8 = ptr)
    (view : enabled = true → WitnessView p m ptr empty)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1491, r, f, m, fs⟩
      (Decision base sp fs err first last m (!enabled || empty)) := by
  x86_block mapped
  rw [no, ite_eq_right (by decide)]
  x86_block mapped
  normArgs args
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [cleanLow _ clean, ite_eq_right (by decide)]
  x86_block mapped
  normArgs args
  iterate 3 refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [mask, start, stop]
  cases enabled
  · rw [ite_eq_left (by decide)]
    exact ⟨(ex.2 1035 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, args, rfl, rfl⟩
  · rw [ite_eq_right (by decide)]
    exact inspectWitness mapped access args rfl rfl miss slot (view rfl) ex

end BtcLean.Impl.ISA.X86.Verify
