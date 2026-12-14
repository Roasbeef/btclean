import BtcLean.Impl.ISA.RV64.EvalCursor

/-!
  # The first RV64 EvalScript cursor test

  The error pointer selects
  one of two copies of the size test and execution data initialization.
  Both branches enter the same loop if the cursor precedes the end.

  Checked claims:
  * Neither path changes the saved signature inputs or s5.
  * Both error pointer paths save the minimal-push flag and test the cursor.
  * The base-version interpreter skips the loop for both empty sizes.
  * The execution data records an initialized code separator position
    of minus one. A separate supplied error slot receives success.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp a v : Word} {width : Nat}

/-- Writable output bytes outside the interpreter's frame. -/
def Output (p : Permissions) (sp a : Word) (n : Nat) : Prop :=
  DataAccess p.writable a n ∧ DisjointRead a n sp 1744

/-- The interpreter may initialize execution data and optionally report an error. -/
def Outputs (p : Permissions) (sp : Word) (r : Nat → Word) : Prop :=
  Output p sp (r 15 + 36) 4 ∧ Output p sp (r 15 + 33) 1 ∧
  (r 16 ≠ 0 → Output p sp (r 16) 4)

private theorem stackRead (out : Output p sp a width)
    (m : Memory) (v off : Word) (n : Nat) (fits : off.toNat + n ≤ 1744) :
    readLE (storeLE width m a v) (sp + off) n = readLE m (sp + off) n := by
  have gap := out.2.field off.toNat n fits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
  exact gap.read_store m v

private theorem wrote {pc : Word} {post : State → Prop}
    (ex : TextAccess p base body.size)
    (ok : DataAccess p.writable a width)
    (mapped : Text.Mapped base body m)
    (run : Text.Mapped base body (storeLE width m a v) →
      CheckedArrives p ⟨pc, regs, storeLE width m a v⟩ post) :
    DataAccess p.writable a width ∧ CheckedArrives p ⟨pc, regs, storeLE width m a v⟩ post := by
  refine ⟨ok, run ?_⟩
  intro i hi
  exact (ok.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m v).trans (mapped i hi)

private theorem mirror {size : Nat} (before : Framed m heap sp size) :
    Framed (storeLE width m a v) (storeLE width heap a v) sp size := by
  intro addr n apart
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := ih (fun j hj => apart j (by omega))
    have same := before.byte apart (Nat.lt_succ_self n)
    rw [readLE, readLE, eq]
    simp only [storeLE, same]

/-- The external writes in program order, omitting the private frame. -/
def result (r : Nat → Word) (m : Memory) : Memory :=
  let start := if r 16 = 0 then m else storeLE 4 m (r 16) 1
  let data := storeLE 1 (storeLE 4 start (r 15 + 36) (-1)) (r 15 + 33) 1
  if r 16 = 0 then data else storeLE 4 data (r 16) 0

/-- The two vectors are empty. The success bit is live across destruction. -/
def Exit (base sp : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 538 ∧ t.regs 2 = sp ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
  t.regs 8 = 1 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ readLE t.mem (sp + 312) 8 = 0 ∧
  Framed (result r m) t.mem sp 1624

local macro "commitStore " ex:ident ok:term : tactic =>
  `(tactic|
    (apply wrote $ex $ok
     · assumption
     intro now
     rv_block now))

local macro "stackAccess " access:ident aligned:ident : term =>
  `(Spend.rvSlot $access $aligned (by decide) (by decide) (by decide))

/-- Before the loop the interpreter writes an optional pending status
and initializes the code separator position. -/
def pending (r : Nat → Word) (m : Memory) : Memory :=
  let start := if r 16 = 0 then m else storeLE 4 m (r 16) 1
  storeLE 1 (storeLE 4 start (r 15 + 36) (-1)) (r 15 + 33) 1

/-- The first iteration or the appropriate empty-program cleanup follows
the cursor test. The minimal-push flag is saved for use by data opcodes. -/
def CursorTested (base sp data : Word) (r regs : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = (if data.toNat < (regs 27).toNat then base + 342
    else if r 16 = 0 then base + 1078 else base + 1126) ∧
  Live r sp t.regs ∧ t.regs 22 = 0 ∧ t.regs 27 = regs 27 ∧
  readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧ Framed (pending r m) t.mem sp 120

set_option maxHeartbeats 2100000 in
-- Reduce the initial error store and the two flag spills.
private theorem supplied {start : Word} (mapped : Text.Mapped base body m)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp regs)
    (ver : regs 22 = 0) (one : regs 14 = 1) (len : (regs 15).toNat ≤ 10029)
    (ready : Ready r sp start m) (outs : Outputs p sp r)
    (present : r 16 ≠ 0) (ex : TextAccess p base body.size) (carry : Bool := false) :
    CheckedArrives p ⟨base + 302, regs, m⟩ (fun t =>
      WithInputs carry (CursorTested base sp start r regs m t)
        (t.regs 21 = regs 21 ∧ SigKept sp m t.mem)) := by
  obtain ⟨stack, gp, tp, vec, script, err⟩ := live
  obtain ⟨cursor, flags, data, _⟩ := ready
  obtain ⟨pos, init, canWrite⟩ := outs
  have status := canWrite present
  rv_block mapped
  rw [err, ite_eq_right (by simpa using present)]
  rv_block mapped
  rw [err, one]
  commitStore ex status.1
  rw [one, ver, ite_eq_left (by decide)]
  rename_i next
  rv_block next
  rw [ite_eq_right (by simpa using len)]
  rv_block next
  rw [stack]
  refine ⟨stackAccess access aligned, stackAccess access aligned, ?_⟩
  simp (disch := decide) only [stackRead status, flags, data]
  commitStore ex pos.1
  rw [stack]
  commitStore ex (stackAccess write aligned)
  rw [stack]
  refine ⟨stackAccess access aligned, ?_⟩
  simp (disch := decide) only [store64, DisjointRead.read_field, stackRead pos,
    stackRead status, cursor]
  commitStore ex (stackAccess write aligned)
  rw [one]
  commitStore ex init.1
  refine ⟨_, .refl, WithInputs.intro
    ⟨?_, ⟨stack, gp, tp, vec, script, err⟩, ver, rfl, ?_, ?_⟩ ⟨rfl, ?_⟩⟩
  · simp only [ite_eq_right present, decide_eq_true_eq]
    rfl
  · dsimp only
    simp (disch := decide) only [stackRead init, Scan.read_eight]
  · dsimp only
    simp only [pending, ite_eq_right present]
    apply mirror
    apply Framed.write (by decide)
    apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  · dsimp only
    simp (disch := decide) only [SigKept, DisjointRead.read_field, stackRead init,
      stackRead pos, stackRead status, true_and]

set_option maxHeartbeats 2100000 in
-- The null error branch performs its own size check and stores in a different order.
private theorem omitted {start : Word} (mapped : Text.Mapped base body m)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp regs)
    (ver : regs 22 = 0) (one : regs 14 = 1) (len : (regs 15).toNat ≤ 10029)
    (ready : Ready r sp start m) (outs : Outputs p sp r)
    (absent : r 16 = 0) (ex : TextAccess p base body.size) (carry : Bool := false) :
    CheckedArrives p ⟨base + 302, regs, m⟩ (fun t =>
      WithInputs carry (CursorTested base sp start r regs m t)
        (t.regs 21 = regs 21 ∧ SigKept sp m t.mem)) := by
  obtain ⟨stack, gp, tp, vec, script, err⟩ := live
  obtain ⟨cursor, flags, data, _⟩ := ready
  obtain ⟨pos, init, _⟩ := outs
  rv_block mapped
  rw [err, absent, ite_eq_left (by decide)]
  rv_block mapped
  rw [one, ver, ite_eq_left (by decide)]
  rv_block mapped
  rw [ite_eq_left (by simpa using len)]
  rv_block mapped
  rw [stack, flags, data]
  refine ⟨stackAccess access aligned, stackAccess access aligned, ?_⟩
  commitStore ex pos.1
  commitStore ex init.1
  rw [stack]
  commitStore ex (stackAccess write aligned)
  rw [stack]
  refine ⟨stackAccess access aligned, ?_⟩
  simp (disch := decide) only [store64, DisjointRead.read_field, stackRead init,
    stackRead pos, cursor]
  commitStore ex (stackAccess write aligned)
  refine ⟨_, .refl, WithInputs.intro
    ⟨?_, ⟨stack, gp, tp, vec, script, err⟩, ver, rfl, ?_, ?_⟩ ⟨rfl, ?_⟩⟩
  · simp only [ite_eq_left absent, decide_eq_true_eq]
    rfl
  · dsimp only
    rw [Scan.read_eight]
  · dsimp only
    simp only [pending, ite_eq_left absent]
    apply Framed.write (by decide)
    apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  · dsimp only
    simp (disch := decide) only [SigKept, DisjointRead.read_field, stackRead init,
      stackRead pos, true_and]

/-- For any base script with a raw size up to 10,029 the interpreter
initializes the execution data, saves the minimal-push bit and selects
the loop entry exactly when the first cursor precedes the end.
Both paths retain the base version and signature inputs. -/
theorem testCursor {start : Word} (mapped : Text.Mapped base body m)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp regs)
    (ver : regs 22 = 0) (one : regs 14 = 1) (len : (regs 15).toNat ≤ 10029)
    (ready : Ready r sp start m) (outs : Outputs p sp r)
    (ex : TextAccess p base body.size) (carry : Bool := false) :
    CheckedArrives p ⟨base + 302, regs, m⟩ (fun t =>
      WithInputs carry (CursorTested base sp start r regs m t)
        (t.regs 21 = regs 21 ∧ SigKept sp m t.mem)) := by
  by_cases h : r 16 = 0
  · exact omitted mapped access write aligned live ver one len ready outs h ex carry
  · exact supplied mapped access write aligned live ver one len ready outs h ex carry

/-- A disjoint frame still describes the memory difference after applying
the same external interpreter writes on both sides. -/
theorem result_frame (r : Nat → Word) {size : Nat} (h : Framed m heap sp size) :
    Framed (result r m) (result r heap) sp size := by
  by_cases absent : r 16 = 0
  · simp only [result, ite_eq_left absent]
    exact mirror (mirror h)
  · simp only [result, ite_eq_right absent]
    exact mirror (mirror (mirror (mirror h)))

/-- A byte range not modified by either output object. -/
def Outside (r : Nat → Word) (a : Word) (n : Nat) : Prop :=
  DisjointRead (r 15 + 36) 4 a n ∧ DisjointRead (r 15 + 33) 1 a n ∧
  (r 16 ≠ 0 → DisjointRead (r 16) 4 a n)

/-- Reads outside the output fields retain their original values. -/
theorem result_read (m : Memory) (h : Outside r a width) :
    readLE (result r m) a width = readLE m a width := by
  by_cases absent : r 16 = 0
  · simp only [result, ite_eq_left absent, h.1.read_store, h.2.1.read_store]
  · simp only [result, ite_eq_right absent, h.1.read_store, h.2.1.read_store,
      (h.2.2 absent).read_store]

/-- Applying the same initial external writes to both memories
preserves their frame relation. -/
theorem pending_frame {size : Nat} (r : Nat → Word) (h : Framed m heap sp size) :
    Framed (pending r m) (pending r heap) sp size := by
  by_cases absent : r 16 = 0
  · simp only [pending, ite_eq_left absent]
    exact mirror (mirror h)
  · simp only [pending, ite_eq_right absent]
    exact mirror (mirror (mirror h))

/-- Other reads retain their initial values across the execution data
writes and optional pending status. -/
theorem pending_read (m : Memory) (h : Outside r a width) :
    readLE (pending r m) a width = readLE m a width := by
  by_cases absent : r 16 = 0
  · simp only [pending, ite_eq_left absent, h.1.read_store, h.2.1.read_store]
  · simp only [pending, ite_eq_right absent, h.1.read_store, h.2.1.read_store,
      (h.2.2 absent).read_store]

/-- A word above the writable prefix of the interpreter frame survives. -/
theorem abovePrefix {size : Nat} (frame : Framed m heap sp size)
    (off : Word) (lo : size ≤ off.toNat) (hi : off.toNat + 8 ≤ 1744) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 := by
  apply frame
  intro i h
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Every word above the private spills survives both the frame
initialization and the pending output writes. -/
theorem pending_slot {size : Nat} (out : Outputs p sp r)
    (frame : Framed (pending r m) heap sp size)
    (off : Word) (lo : size ≤ off.toNat) (hi : off.toNat + 8 ≤ 1744) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 := by
  rw [abovePrefix frame off lo hi]
  apply pending_read
  obtain ⟨pos, init, err⟩ := out
  refine ⟨?_, ?_, fun h => ?_⟩
  · simpa using pos.2.field off.toNat 8 hi
  · simpa using init.2.field off.toNat 8 hi
  · simpa using (err h).2.field off.toNat 8 hi

/-- With or without an error slot the interpreter initializes the execution
data, stores success if requested and goes directly to vector cleanup. -/
theorem skip (mapped : Text.Mapped base body m)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp regs)
    (ver : regs 22 = 0) (one : regs 14 = 1) (len : regs 15 = 0 ∨ regs 15 = 29)
    (ready : Ready r sp (regs 27) m) (outs : Outputs p sp r)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 302, regs, m⟩ (Exit base sp r m) := by
  have small : (regs 15).toNat ≤ 10029 := by
    rcases len with h | h <;> rw [h] <;> decide
  obtain ⟨⟨pc, rs, out⟩, path, dest, kept, _, _, _, frame⟩ :=
    testCursor mapped access write aligned live ver one small ready outs ex
  dsimp only at dest kept frame
  rw [ite_eq_right (lt_irrefl _)] at dest
  apply afterTrace path
  have now := path.mapped mapped ex.2
  dsimp only at now
  obtain ⟨stack, gp, tp, _, _, err⟩ := kept
  obtain ⟨_, _, _, first, second, last⟩ := ready
  have keep := pending_slot outs frame
  have big : Framed (pending r m) out sp 1624 :=
    fun a n h => frame a n (fun i hi => le_trans (by decide : 120 ≤ 1624) (h i hi))
  by_cases h : r 16 = 0
  · rw [ite_eq_left h] at dest
    subst pc
    rv_block now
    rw [stack]
    refine ⟨stackAccess access aligned, stackAccess access aligned, ?_⟩
    simp (disch := decide) only [keep, second, last]
    refine ⟨_, .refl, rfl, stack, gp, tp, rfl, rfl, rfl,
      (keep _ (by decide) (by decide)).trans first, ?_⟩
    simpa only [result, pending, ite_eq_left h] using big
  · rw [ite_eq_right h] at dest
    subst pc
    have status := outs.2.2 h
    rv_block now
    rw [stack, err]
    refine ⟨stackAccess access aligned, stackAccess access aligned, ?_⟩
    simp (disch := decide) only [keep, second, last]
    commitStore ex status.1
    refine ⟨_, .refl, rfl, stack, gp, tp, rfl, rfl, rfl, ?_, ?_⟩
    · dsimp only
      simp (disch := decide) only [stackRead status, keep, first]
    · dsimp only
      simp only [result, ite_eq_right h]
      apply mirror
      simpa only [pending, ite_eq_right h] using big

/-- The error output when present occupies a separate field from both
writes to the interpreter's execution data. -/
def Separate (r : Nat → Word) : Prop :=
  r 16 ≠ 0 → DisjointRead (r 16) 4 (r 15 + 36) 4 ∧ DisjointRead (r 16) 4 (r 15 + 33) 1

private theorem initializedByte (m : Memory) (a : Word) :
    readLE (storeLE 1 m a 1) a 1 = 1 := by
  rw [readByte]
  simp [storeLE]

/-- The output fields contain the initial code separator position,
its initialization bit and the zero success code if requested. -/
theorem result_fields (m : Memory) (sep : Separate r) :
    (readLE (result r m) (r 15 + 36) 4).truncate 32 = -1 ∧
    readLE (result r m) (r 15 + 33) 1 = 1 ∧
    (r 16 ≠ 0 → (readLE (result r m) (r 16) 4).truncate 32 = 0) := by
  by_cases absent : r 16 = 0
  · simp only [result, ite_eq_left absent]
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), readLE_store32, initializedByte]
    exact ⟨rfl, rfl, fun h => (h absent).elim⟩
  · simp only [result, ite_eq_right absent]
    obtain ⟨pos, init⟩ := sep absent
    rw [pos.read_store, init.read_store, DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      readLE_store32, initializedByte]
    exact ⟨rfl, rfl, fun _ => readLE_store32 ..⟩

end BtcLean.Impl.ISA.RV64.Eval
