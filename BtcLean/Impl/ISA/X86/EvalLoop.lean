import BtcLean.Impl.ISA.X86.EvalCursor

/-!
  # Success branches of the x86-64 EvalScript loop

  The null error path and the path with an error slot each set
  the execution data fields and compare the start and end cursors.
  The latter stores an initial error and replaces it with success
  in a separate block near the end of the function.

  Checked claims:
  * Both pointer choices enter the loop when another byte remains.
  * Both empty paths skip the opcode loop and reach vector cleanup.
  * A balanced final iteration joins the same cleanup with status zero.
  * The execution data and optional error writes are the only
    changes outside the temporary stack frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err data a v : Word} {width : Nat}

/-- An interpreter output is writable and separate from the stack. -/
def Output (p : Permissions) (sp a : Word) (n : Nat) : Prop :=
  UserSpan p.writable a n ∧ DisjointRead a n sp 1848

/-- Both execution data fields and the supplied error slot can be written. -/
def Outputs (p : Permissions) (sp err data : Word) : Prop :=
  Output p sp (data + 36) 4 ∧ Output p sp (data + 33) 1 ∧
  (err ≠ 0 → Output p sp err 4)

private theorem stackRead (out : Output p sp a width)
    (m : Memory) (v off : Word) (n : Nat) (fits : off.toNat + n ≤ 1848) :
    readLE (storeLE width m a v) (sp + off) n = readLE m (sp + off) n := by
  have gap := out.2.field off.toNat n fits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
  exact gap.read_store m v

private theorem wrote {pc : Word} {post : State → Prop} {code : Array (BitVec 8)}
    (ex : UserSpan p.executable base code.size)
    (ok : UserSpan p.writable a width) (mapped : Mapped base code m)
    (run : Mapped base code (storeLE width m a v) →
      CheckedArrives p ⟨pc, r, f, storeLE width m a v, fs⟩ post) :
    UserSpan p.writable a width ∧
      CheckedArrives p ⟨pc, r, f, storeLE width m a v, fs⟩ post :=
  ⟨ok, run (mapStore mapped ex ok)⟩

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

/-- Before entering the loop, the interpreter initializes the execution
fields and writes the pending error value if an error slot is supplied. -/
def pending (err data : Word) (m : Memory) : Memory :=
  let start := if err = 0 then m else storeLE 4 m err 1
  storeLE 1 (storeLE 4 start (data + 36) (-1)) (data + 33) 1

/-- The interpreter writes these fields in order outside its private frame. -/
def result (err data : Word) (m : Memory) : Memory :=
  let filled := pending err data m
  if err = 0 then filled else storeLE 4 filled err 0

/-- Both vector pointers are null and the version success byte is live. -/
def Exit (base fs sp err data : Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 1344 ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.fsBase = fs ∧
  t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 1 ∧ readLE t.mem (sp + 288#64) 8 = 0 ∧
  Framed (result err data m) t.mem sp 1784

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

local macro "normBp " bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$bp:term, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

local macro "commitStore " ex:ident ok:term : tactic =>
  `(tactic|
    (apply wrote $ex $ok
     · assumption
     intro now
     x86_block now))

local macro "slot " access:ident : term =>
  `(Spend.xSlot $access (by decide))

variable {script : Word}

/-- The cursor test preserves the live registers and saves the minimal-push
bit from the incoming flags. Its two private flag slots occupy five bytes. -/
def Started (base fs sp script err data : Word) (m : Memory) (t : State) : Prop :=
  t.pc = (if (readLE m (sp + 88#64) 8).toNat < (readLE m (sp + 144#64) 8).toNat
    then base + 408 else if err = 0 then base + 946 else base + 8094) ∧
  Live sp script t.regs ∧ t.fsBase = fs ∧
  Framed (pending err data m) t.mem (sp + 67#64) 5 ∧
  (readLE t.mem (sp + 68#64) 4).truncate 32 = (readLE m (sp + 104#64) 4).truncate 32 &&& 64

private theorem beforeLoop {x y : Word} :
    Framed m (storeLE 1 (storeLE 4 m (sp + 68#64) x) (sp + 67#64) y)
      (sp + 67#64) 5 := by
  have key : sp + 68#64 = sp + 67#64 + 1#64 := by rw [BitVec.add_assoc]; rfl
  rw [key]
  intro addr n gap
  have first : DisjointRead (sp + 67#64) 1 addr n :=
    fun i hi => le_trans (by decide : 1 ≤ 5) (gap i hi)
  rw [first.read_store, (gap.storeField 1 4 (by decide)).read_store]

/-- Both status-pointer paths write the initial execution data. The
cursor comparison determines whether the interpreter enters the loop. -/
theorem testLoop (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (live : Live sp script r) (args : Fields m sp err data)
    (late : err ≠ 0 → (base + 8094).toNat < 2 ^ 47)
    (outs : Outputs p sp err data) (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨if err = 0 then base + 886 else base + 335, r, f, m, fs⟩
      (Started base fs sp script err data m) := by
  obtain ⟨stack, bp, scriptEq⟩ := live
  obtain ⟨slotEq, ptr, one⟩ := args
  obtain ⟨pos, init, status⟩ := outs
  have valid := (ex.2 408 (by decide +kernel)).1
  split
  · rename_i absent
    x86_block mapped
    normBp bp
    refine ⟨slot access, slot access, ?_⟩
    commitStore ex (slot write)
    normBp bp
    refine ⟨slot access, ?_⟩
    simp (disch := decide) only [DisjointRead.read_field, ptr]
    commitStore ex (slot write)
    normBp bp
    commitStore ex pos.1
    normBp bp
    commitStore ex init.1
    normBp bp
    refine ⟨slot access, ?_⟩
    simp (disch := decide) only [stackRead init, stackRead pos, DisjointRead.read_field]
    simp only [decide_eq_true_eq]
    have dest : (if (readLE m (sp + 88#64) 8).toNat < (readLE m (sp + 144#64) 8).toNat
        then base + 408 else base + 946).toNat < 2 ^ 47 := by
      split
      · exact valid
      · exact (ex.2 946 (by decide +kernel)).1
    refine ⟨dest, _, .refl, ?_, ⟨stack, bp, scriptEq⟩, rfl, ?_, ?_⟩
    · rw [ite_eq_left absent]
      rfl
    · dsimp only
      rw [pending, ite_eq_left absent]
      apply mirror
      apply mirror
      exact beforeLoop
    · dsimp only
      simp (disch := decide) only [stackRead init, stackRead pos, DisjointRead.read_field,
        readLE_store32]
      simp
  · rename_i present
    have out := status present
    x86_block mapped
    normBp bp
    rw [slotEq, show err + 0 = err from BitVec.add_zero err]
    refine ⟨slot access, slot access, ?_⟩
    commitStore ex out.1
    normBp bp
    rw [stackRead out _ _ _ _ (by decide)]
    refine ⟨slot access, ?_⟩
    commitStore ex (slot write)
    normBp bp
    refine ⟨slot access, ?_⟩
    simp (disch := decide) only [DisjointRead.read_field, stackRead out, ptr]
    commitStore ex (slot write)
    normBp bp
    commitStore ex pos.1
    normBp bp
    commitStore ex init.1
    normBp bp
    refine ⟨slot access, ?_⟩
    simp (disch := decide) only [stackRead init, stackRead pos, DisjointRead.read_field,
      stackRead out]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
    have dest : (if (readLE m (sp + 88#64) 8).toNat < (readLE m (sp + 144#64) 8).toNat
        then base + 408 else base + 8094).toNat < 2 ^ 47 := by
      split
      · exact valid
      · exact late present
    refine ⟨dest, _, .refl, ?_, ⟨stack, bp, scriptEq⟩, rfl, ?_, ?_⟩
    · rw [ite_eq_right present]
      rfl
    · dsimp only
      rw [pending, ite_eq_right present]
      apply mirror
      apply mirror
      exact beforeLoop
    · dsimp only
      simp (disch := decide) only [stackRead init, stackRead pos, DisjointRead.read_field,
        readLE_store32]
      simp

/-- The same output updates preserve differences confined to the frame. -/
theorem pending_frame (err data : Word) {size : Nat} (h : Framed m heap sp size) :
    Framed (pending err data m) (pending err data heap) sp size := by
  by_cases absent : err = 0
  · simp only [pending, ite_eq_left absent]
    exact mirror (mirror h)
  · simp only [pending, ite_eq_right absent]
    exact mirror (mirror (mirror h))

/-- Reads outside the execution data and optional error fields are preserved. -/
def Outside (err data a : Word) (n : Nat) : Prop :=
  DisjointRead (data + 36) 4 a n ∧ DisjointRead (data + 33) 1 a n ∧
  (err ≠ 0 → DisjointRead err 4 a n)

/-- Pending writes retain the original values outside the output fields. -/
theorem pending_read (m : Memory) (h : Outside err data a width) :
    readLE (pending err data m) a width = readLE m a width := by
  by_cases absent : err = 0
  · simp only [pending, ite_eq_left absent, h.1.read_store, h.2.1.read_store]
  · simp only [pending, ite_eq_right absent, h.1.read_store, h.2.1.read_store,
      (h.2.2 absent).read_store]

/-- Each read in the interpreter frame outside the two private flags
has its original value after the initial output stores. -/
theorem initialRead (out : Outputs p sp err data)
    (frame : Framed (pending err data m) heap (sp + 67#64) 5) (off : Word) (n : Nat)
    (fits : off.toNat + n ≤ 1848)
    (gap : ∀ i : Fin n, 5 ≤ (off + BitVec.ofNat 64 i.val - 67#64).toNat) :
    readLE heap (sp + off) n = readLE m (sp + off) n := by
  rw [frame _ _ (DisjointRead.atOffsets sp gap)]
  by_cases h : err = 0
  · simp (disch := assumption) only [pending, ite_eq_left h, stackRead out.2.1, stackRead out.1]
  · simp (disch := assumption) only [pending, ite_eq_right h, stackRead out.2.1, stackRead out.1,
      stackRead (out.2.2 h)]

private def reportBytes := isa_region coreAMD64EvalScript 8094 40
private def report := reportBytes.val

/-- Protected executable bytes retain the same contents along a checked trace. -/
theorem preserve {s t : State} {code : Array (BitVec 8)}
    (path : CheckedTrace p s t) (mapped : Mapped base code s.mem)
    (ex : UserSpan p.executable base code.size) :
    Mapped base code t.mem := fun i hi =>
  (CheckedTrace.frame path (p.protectedCode _ (ex.2 i hi).2)).trans (mapped i hi)

/-- Success keeps the data buffer address when entering the destructor tests. -/
def CleanupAt (base fs sp buf : Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 1344 ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.fsBase = fs ∧
  t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 1 ∧ readLE t.mem (sp + 288#64) 8 = buf ∧
  t.mem = m

/-- The success branch reaches the destructor tests with two null
vectors and the saved success byte. -/
def Cleanup (base fs sp : Word) (m : Memory) (t : State) : Prop :=
  CleanupAt base fs sp 0 m t

set_option maxHeartbeats 1100000 in
-- Check the jump from the separate success block back to vector cleanup.
private theorem clear {buf : Word} (mapped : Mapped (base + 8094) report heap)
    (access : UserSpan p.readable sp 1848) (stack : r 4 = sp) (bp : r 5 = sp + 1840)
    (slotEq : readLE heap (sp + 152#64) 8 = err) (one : readLE heap (sp + 66#64) 1 = 1)
    (first : readLE heap (sp + 288#64) 8 = buf) (second : readLE heap (sp + 320#64) 8 = 0)
    (last : readLE heap (sp + 328#64) 8 = 0) (out : Output p sp err 4)
    (valid : (base + 1344).toNat < 2 ^ 47)
    (fetch : UserSpan p.executable (base + 8094) report.size) :
    CheckedArrives p ⟨base + 8094, r, f, heap, fs⟩
      (CleanupAt base fs sp buf (storeLE 4 heap err 0)) := by
  rw [← BitVec.add_zero (base + 8094)]
  x86_block mapped
  normBp bp
  rw [slotEq, show err + 0 = err from BitVec.add_zero err, last, second, one]
  refine ⟨slot access, slot access, slot access, slot access, ?_⟩
  rw [show base + 8129#64 = (base + 8094) + 35#64 by rw [BitVec.add_assoc]; rfl]
  commitStore fetch out.1
  refine ⟨valid, _, .refl, rfl, stack, bp, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only
    exact (stackRead out _ _ _ _ (by decide)).trans first
  · rfl

set_option maxHeartbeats 1000000 in
-- Combine the common cursor test with the two empty-script paths.
/-- Both error pointer branches skip the opcode loop and arrive at
cleanup with success and the specified execution data updates. -/
theorem skip (mapped : Mapped base body m)
    (text : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (stack : r 4 = sp) (bp : r 5 = sp + 1840)
    (ready : Ready m sp err data) (outs : Outputs p sp err data)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨if err = 0 then base + 886 else base + 335, r, f, m, fs⟩
      (Exit base fs sp err data m) := by
  have fits : 8094 + 40 ≤ coreAMD64EvalScript.size := by decide +kernel
  have late := region_mapped text 8094 40
  have fetch := region_span exec fits
  have eq : report = region coreAMD64EvalScript 8094 40 := reportBytes.property
  rw [← eq] at late fetch
  have valid : (base + 8094).toNat < 2 ^ 47 := by
    simpa using (fetch.2 0 (by decide +kernel)).1
  obtain ⟨args, cursor, first, second, last⟩ := ready
  obtain ⟨canonical, ⟨pc, regs, flags, heap, seg⟩, path, dest, ⟨top, basePtr, _⟩,
      fsEq, frame, _⟩ := testLoop (f := f) (fs := fs) mapped access write
    ⟨stack, bp, rfl⟩ args (fun _ => valid) outs ex
  dsimp only at dest top basePtr fsEq frame
  rw [cursor, ite_eq_right (by simp)] at dest
  subst pc seg
  have fromEntry := initialRead outs frame
  have cur := (fromEntry 288#64 8 (by decide) (by decide)).trans first
  have alt := (fromEntry 320#64 8 (by decide) (by decide)).trans second
  have endPtr := (fromEntry 328#64 8 (by decide) (by decide)).trans last
  have one := (fromEntry 66#64 1 (by decide) (by decide)).trans args.2.2
  have writes : Framed (pending err data m) heap sp 1784 :=
    fun a n gap => frame _ _ (gap.storeField 67 5 (by decide))
  have target := (ex.2 1344 (by decide +kernel)).1
  by_cases absent : err = 0
  · rw [show (if err = 0 then base + 946 else base + 8094) = base + 946 from
      ite_eq_left absent] at path
    refine ⟨canonical, ?_⟩
    have current := preserve path mapped ex
    suffices run : CheckedArrives p ⟨base + 946, regs, flags, heap, fs⟩
        (Exit base fs sp err data m) by
      obtain ⟨_, t, suffix, exit⟩ := run
      exact ⟨t, path.trans suffix, exit⟩
    x86_block current
    normBp basePtr
    refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide),
      Spend.xSlot access (by decide), ?_⟩
    rw [endPtr, alt, one]
    refine ⟨target, _, .refl, rfl, top, basePtr, rfl, rfl, rfl, rfl, cur, ?_⟩
    rw [result, ite_eq_left absent]
    exact writes
  rw [show (if err = 0 then base + 946 else base + 8094) = base + 8094 from
    ite_eq_right absent] at path
  have slotEq := (fromEntry 152#64 8 (by decide) (by decide)).trans args.1
  obtain ⟨_, t, done, pc, spEq, bpEq, thread, front, back, yes, vec, memEq⟩ :=
    clear (f := flags) (fs := fs) (preserve path late fetch) access top basePtr slotEq one
      cur alt endPtr (outs.2.2 absent) target fetch
  refine ⟨canonical, t, path.trans done, pc, spEq, bpEq, thread, front, back, yes, vec, ?_⟩
  rw [memEq, result, ite_eq_right absent]
  exact mirror writes

/-- The same output updates preserve differences confined to the frame. -/
theorem result_frame (err data : Word) {size : Nat} (h : Framed m heap sp size) :
    Framed (result err data m) (result err data heap) sp size := by
  by_cases absent : err = 0
  · simp only [result, pending, ite_eq_left absent]
    exact mirror (mirror h)
  · simp only [result, pending, ite_eq_right absent]
    exact mirror (mirror (mirror (mirror h)))

/-- The result has the original values outside the output fields. -/
theorem result_read (m : Memory) (h : Outside err data a width) :
    readLE (result err data m) a width = readLE m a width := by
  by_cases absent : err = 0
  · simp only [result, pending, ite_eq_left absent, h.1.read_store, h.2.1.read_store]
  · simp only [result, pending, ite_eq_right absent, h.1.read_store, h.2.1.read_store,
      (h.2.2 absent).read_store]

private def testBytes := isa_region coreAMD64EvalScript 8080 14

/-- Successful execution sets the optional error code to SCRIPT_ERR_OK. -/
def reportSuccess (m : Memory) (err : Word) :=
  if err = 0 then m else storeLE 4 m err 0

set_option maxHeartbeats 1500000 in
-- Check both jumps from the late error test back into earlier code.
/-- After the last opcode and a balanced conditional stack, the linked
interpreter clears the optional error word and loads both vector pointers. -/
theorem succeedWith {buf : Word} (mapped : Mapped base body m)
    (text : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (stack : r 4 = sp) (bp : r 5 = sp + 1840)
    (slotEq : readLE m (sp + 152#64) 8 = err) (one : readLE m (sp + 66#64) 1 = 1)
    (first : readLE m (sp + 288#64) 8 = buf) (second : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (out : err ≠ 0 → Output p sp err 4)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 8080, r, f, m, fs⟩
      (CleanupAt base fs sp buf (reportSuccess m err)) := by
  have test := region_mapped text 8080 14
  have read := region_span exec (show 8080 + 14 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [← testBytes.property] at test read
  have valid := (ex.2 1344 (by decide +kernel)).1
  rw [← BitVec.add_zero (base + 8080)]
  x86_block test
  normBp bp
  refine ⟨slot access, ?_⟩
  rw [slotEq]
  by_cases absent : err = 0
  · rw [ite_eq_left (by simp [absent]), reportSuccess, ite_eq_left absent]
    x86_block mapped
    normBp bp
    rw [last, second, one]
    exact ⟨slot access, slot access, slot access, valid, _, .refl, rfl, stack, bp, rfl, rfl,
      rfl, rfl, first, rfl⟩
  rw [ite_eq_right (by simpa using absent), reportSuccess, ite_eq_right absent]
  have fits : 8094 + 40 ≤ coreAMD64EvalScript.size := by decide +kernel
  have late := region_mapped text 8094 40
  have fetch := region_span exec fits
  have eq : report = region coreAMD64EvalScript 8094 40 := reportBytes.property
  rw [← eq] at late fetch
  exact clear late access stack bp slotEq one first second last (out absent) valid fetch

/-- After the last opcode and a balanced conditional stack, the linked
interpreter with null temporary storage reaches cleanup with success. -/
theorem succeed (mapped : Mapped base body m)
    (text : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (stack : r 4 = sp) (bp : r 5 = sp + 1840)
    (slotEq : readLE m (sp + 152#64) 8 = err) (one : readLE m (sp + 66#64) 1 = 1)
    (first : readLE m (sp + 288#64) 8 = 0) (second : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (out : err ≠ 0 → Output p sp err 4)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 8080, r, f, m, fs⟩
      (Cleanup base fs sp (reportSuccess m err)) :=
  succeedWith mapped text exec access stack bp slotEq one first second last out ex

end BtcLean.Impl.ISA.X86.Eval
