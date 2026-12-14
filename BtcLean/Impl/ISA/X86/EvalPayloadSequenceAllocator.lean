import BtcLean.Impl.ISA.X86.EvalPayloadSequenceSpill

/-!
  # The linked x86-64 operator new on an in-place push

  The two scratch words below the interpreter's link hold RBX
  and the inner call's return address. The replay supplies a
  non-null pointer at the malloc entry.

  Checked claims:
  * The checked prefix reaches the linked call with both saves intact.
  * After malloc, operator new restores RBX and returns through
    the original link preserving the required live bytes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {base bias sp low array ptr fs : Word}
  {r regs : Nat → Word} {m heap : Memory} {f : Flags} {n count : Nat}

private def saves (m : Memory) (base low saved : Word) : Memory :=
  storeLE 8 (storeLE 8 m (low + 8) saved) low (base + 28)

private theorem allocate
    (mapped : Mapped base coreAMD64OperatorNew m)
    (write : UserSpan p.writable low 16)
    (stack : r 4 = low + 16) (pos : r 7 ≠ 0)
    (target : (base + -0xaa50e8).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64OperatorNew.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + -0xaa50e8 ∧ t.regs 4 = low ∧ t.regs 7 = r 7 ∧
      t.mem = saves m base low (r 3) ∧ t.fsBase = fs ∧
      ∀ j, j ∈ [5, 12, 13, 14, 15] → t.regs j = r j) := by
  rw [← BitVec.add_zero base]
  x86_block mapped
  simp only [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have slot := Spend.xSlot (off := 8#64) (n := 8) write (by decide)
  refine ⟨slot, ?_⟩
  have next := Eval.mapStore (v := r 3) mapped ex slot
  x86_block next
  rw [ite_eq_left (by simpa using pos)]
  simp (config := { decide := true }) only [put_apply, ↓reduceIte, true_and,
    show low + 8#64 - 8 = low from BitVec.add_sub_cancel _ _, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simpa using write.field 0 8 (by decide)
  · exact target
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl) <;> rfl

private theorem returned
    (mapped : Mapped base coreAMD64OperatorNew heap)
    (access : UserSpan p.readable low 24)
    (saved : readLE heap (low + 8) 8 = r 3)
    (link : readLE heap (low + 16) 8 = readLE m (r 4) 8)
    (valid : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (callee : ∀ j, j ∈ [5, 12, 13, 14, 15] → regs j = r j)
    (nonzero : ptr ≠ 0)
    (ex : UserSpan p.executable base coreAMD64OperatorNew.size) :
    Returns p ⟨base + 28, put (put regs 4 (low + 8)) 0 ptr, .unknown, heap, fs⟩
      (fun t => t.pc = readLE m (r 4) 8 ∧ t.regs 4 = low + 24 ∧ t.fsBase = fs ∧
        t.regs 0 = ptr ∧ t.mem = heap ∧
        ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  change RunToRet (some p) _ _
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64OperatorNew.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [ite_eq_right (by simpa using nonzero)]
  x86_block mapped
  simp only [BitVec.reduceAdd, saved]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_, link, rfl, ?_⟩
  · exact link.symm ▸ valid
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
      simp (config := { decide := true }) (disch := decide) only [↓reduceIte, callee]

private theorem savedWords {saved : Word}
    (write : UserSpan p.writable (sp - 24) 16)
    (apart : DisjointRead (sp - 24) 16 array (24 * count)) :
    Tokenizer.Keeps (spareLive (spareKept live sp) array count)
      m (saves m base (sp - 24) saved) := by
  have scratch : Span (fun x => ¬spareLive (spareKept live sp) array count x) (sp - 24) 16 := by
    refine ⟨write.1, ?_⟩
    intro i hi h
    rcases h with ⟨_, gap⟩ | slot
    · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at gap
      omega
    · exact Nat.not_lt.mpr (apart.flip i hi) slot
  have first := scratch.field 0 8 (by decide)
  rw [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at first
  intro x hx
  exact (first.store_outside (fun h => h hx) _ _).trans
    ((scratch.field 8 8 (by decide)).store_outside (fun h => h hx) _ _)

/-- With the replay's non-null malloc response, the linked operator
saves both words below the in-place push's return link. Its RET
restores the caller and preserves every protected byte outside the
two writes. The new payload is fresh even for the scratch words. -/
theorem linkedResponse
    (mapped : Mapped (bias + coreAMD64OperatorNewBase) coreAMD64OperatorNew m)
    (ex : UserSpan p.executable (bias + coreAMD64OperatorNewBase) coreAMD64OperatorNew.size)
    (target : (bias + 0x5a5d8).toNat < 2 ^ 47)
    (read : UserSpan p.readable (sp - 24) 24)
    (write : UserSpan p.writable (sp - 24) 16)
    (scratch : Span live (sp - 24) 16)
    (apart : DisjointRead (sp - 24) 16 array (24 * count))
    (stack : r 4 = sp - 8) (aligned : (sp - 8).toNat % 16 = 8)
    (link : readLE m (sp - 8) 8 = spareBase bias + 730)
    (valid : (spareBase bias + 730).toNat < 2 ^ 47)
    (arg : r 7 = word n) (pos : 0 < n) (bound : n ≤ 520)
    (alloc : StackCopy.DataAllocation (spareLive live array count) p ptr n) :
    let start : State := ⟨bias + coreAMD64OperatorNewBase, r, f, m, fs⟩
    ∃ call, CheckedTrace p start call ∧ call.pc = bias + 0x5a5d8 ∧
      call.regs 7 = word n ∧ call.regs 4 = sp - 24 ∧ (call.regs 4).toNat % 16 = 8 ∧
      readLE call.mem (call.regs 4) 8 = bias + coreAMD64OperatorNewBase + 28 ∧
      readLE call.mem (call.regs 4 + 8) 8 = r 3 ∧
      readLE call.mem (sp - 8) 8 = spareBase bias + 730 ∧
      Returns p ⟨readLE call.mem (call.regs 4) 8, put (put call.regs 4
        (call.regs 4 + 8)) 0 ptr, .unknown, call.mem, call.fsBase⟩ (fun t =>
        t.mem = call.mem ∧ t.regs 0 = ptr ∧
        GetOp.Resumes (spareLive (spareKept live sp) array count) start t ∧
        StackCopy.DataAllocation (spareLive live array count) p (t.regs 0) n ∧
        DisjointRead (sp - 24) 16 (t.regs 0) n) := by
  have dest : bias + coreAMD64OperatorNewBase + -0xaa50e8 = bias + 0x5a5d8 := by
    rw [BitVec.add_assoc]
    rfl
  have high : sp - 24 + 16 = sp - 8 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have nonzero : r 7 ≠ 0 := by
    intro h
    have eq := congrArg BitVec.toNat (arg.symm.trans h)
    simp [word] at eq
    omega
  obtain ⟨_, call, run, pc, top, size, stores, tls, callee⟩ :=
    allocate (f := f) (fs := fs) mapped write (stack.trans high.symm) nonzero
      (by rw [dest]; exact target) ex
  have first : readLE call.mem (sp - 24) 8 = bias + coreAMD64OperatorNewBase + 28 := by
    rw [stores, saves, Scan.read_eight]
  have second : readLE call.mem (sp - 24 + 8) 8 = r 3 := by
    rw [stores, saves]
    have apart : DisjointRead (sp - 24) 8 (sp - 24 + 8) 8 := by
      simpa using (DisjointRead.atOffsets (sp - 24) (dst := 0) (src := 8) (width := 8)
        (count := 8) (by decide))
    rw [apart.read_store, Scan.read_eight]
  have original : readLE call.mem (sp - 24 + 16) 8 = readLE m (r 4) 8 := by
    rw [stores, saves, stack, ← high]
    have apart : DisjointRead (sp - 24) 8 (sp - 24 + 16) 8 := by
      simpa using (DisjointRead.atOffsets (sp - 24) (dst := 0) (src := 16) (width := 8)
        (count := 8) (by decide))
    rw [apart.read_store, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  refine ⟨call, run, pc.trans dest, size.trans arg, top, ?_⟩
  rw [top, first]
  refine ⟨?_, rfl, second, ?_, ?_⟩
  · rw [← high, BitVec.toNat_add] at aligned
    change ((sp - 24).toNat + 16) % 2 ^ 64 % 16 = 8 at aligned
    omega
  · rw [high, stack, link] at original
    exact original
  rw [tls]
  obtain ⟨before, t, steps, decoded, last, ret, rsp, thread, val, mem, restore⟩ :=
    returned (Eval.preserve run mapped ex) read second original (by rw [stack, link]; exact valid)
      callee alloc.1.1 ex
  have keep : Tokenizer.Keeps (spareLive (spareKept live sp) array count) m t.mem := by
    rw [mem, stores]
    exact savedWords write apart
  rw [BitVec.sub_add_cancel] at rsp
  refine ⟨before, t, steps, decoded, last, mem, val, ⟨ret, ?_, thread, restore, keep⟩, ?_⟩
  · change t.regs 4 = r 4 + 8
    rw [rsp, stack, BitVec.sub_add_cancel]
  · rw [val]
    exact ⟨alloc, alloc.1.apart (scratch.mono (fun _ h => .inl h))⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
