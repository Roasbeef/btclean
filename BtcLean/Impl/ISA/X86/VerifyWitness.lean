import BtcLean.Impl.ISA.X86.VerifyEntry

/-!
  # Witness selection in x86-64 VerifyScript

  The guard and the static empty witness are at fixed displacements
  from the linked entry. The initialized path chooses the supplied
  witness when present and the static object otherwise.

  Checked claims:
  * The witness slot records the chosen pointer in both cases.
  * The error write is optional and SIGPUSHONLY is disabled.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base sp fs canary err : Word}

/-- Relocation preserves both RIP-relative references into the static witness. -/
theorem locations (bias : Word) :
    let pc := bias + coreAMD64VerifyScriptBase
    pc + 0x79fb18#64 = bias + coreAMD64WitnessGuard ∧
    pc + 0x79fb20#64 = bias + coreAMD64EmptyWitness := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

local macro "normBp " bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$bp:term, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

private theorem nonzero {v : Word} (h : v.truncate 8 ≠ 0) :
    ((((v.truncate 8).signExtend 64).truncate 32).zeroExtend 64 == 0) = false := by
  bv_decide

/-- Selection uses the caller's witness unless the pointer is null. -/
def witness (base arg : Word) : Word :=
  if arg = 0 then base + 0x79fb20#64 else arg

/-- The initialized guard bypasses the acquisition helper. The
verifier stores the caller's witness or the static empty object. -/
theorem choose (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (live : Live sp (r 9) regs)
    (guard : UserSpan p.readable (base + 0x79fb18#64) 1)
    (set : (readLE m (base + 0x79fb18#64) 1).truncate 8 ≠ 0)
    (saved : Saved m sp canary r) (inputs : Inputs m sp r)
    (arg : readLE m (sp + 1952#64) 8 = r 2)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 74, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 119 ∧ Live sp (r 9) t.regs ∧ t.fsBase = fs ∧
      Framed m t.mem sp 2632 ∧ Saved t.mem sp canary r ∧ Inputs t.mem sp r ∧
      readLE t.mem (sp + 1952#64) 8 = witness base (r 2)) := by
  have bp := live.2.1
  x86_block mapped
  normBp bp
  refine ⟨guard, ?_⟩
  rw [nonzero set, ite_eq_right (by decide)]
  x86_block mapped
  normBp bp
  rw [arg]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  have bound : 119 < part.size := by decide +kernel
  unfold witness
  by_cases absent : r 2 = 0
  case' pos => rw [ite_eq_right (show ¬(!(r 2 == 0)) = true by simp [absent])]
  case' neg => rw [ite_eq_left (show (!(r 2 == 0)) = true by simpa using absent)]
  all_goals
    simp (config := { decide := true }) only [absent, put_apply, ↓reduceIte, bp,
      BitVec.add_assoc, BitVec.reduceAdd, true_and]
    refine ⟨Spend.xSlot write (by decide), (ex.2 119 bound).1, _, .refl, rfl, ?_, rfl,
      Framed.write (by decide) (fun _ _ _ => rfl), ?_⟩
    · exact ⟨live.1, bp, live.2.2⟩
    · dsimp only
      simp (disch := decide) only [Saved, Inputs, DisjointRead.read_field, Scan.read_eight]
      exact ⟨saved, inputs, trivial⟩

/-- The optional error output occupies a writable field above or
below the combined stack region. -/
def Status (p : Permissions) (sp err : Word) : Prop :=
  err ≠ 0 → UserSpan p.writable err 4 ∧ DisjointRead err 4 sp 2632

/-- Store a status code when an error pointer is present. -/
def report (m : Memory) (err code : Word) : Memory :=
  if err = 0 then m else storeLE 4 m err code

/-- Reporting an error does not change any field of the verifier stack. -/
theorem report_read (status : Status p sp err) (m : Memory) (code off : Word)
    (n : Nat) (fits : off.toNat + n ≤ 2632) :
    readLE (report m err code) (sp + off) n = readLE m (sp + off) n := by
  unfold report
  split
  · rfl
  rename_i h
  have safe := (status h).2.field off.toNat n fits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at safe
  exact safe.read_store _ _

/-- Reporting an error preserves all executable bytes. -/
theorem report_mapped {code : Array (BitVec 8)} (status : Status p sp err)
    (mapped : Mapped base code m) (ex : UserSpan p.executable base code.size)
    (v : Word) : Mapped base code (report m err v) := by
  unfold report
  split
  · exact mapped
  rename_i h
  exact Eval.mapStore mapped ex (status h).1

private theorem initial (mapped : Mapped base part m)
    (live : Live sp err regs) (status : Status p sp err)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 119, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 131 ∧ t.regs = regs ∧ t.fsBase = fs ∧ t.mem = report m err 1) := by
  have bound : 131 < part.size := by decide +kernel
  x86_block mapped
  rw [live.2.2]
  simp only [beq_iff_eq, report]
  split
  · exact ⟨(ex.2 131 bound).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rename_i present
  x86_block mapped
  simp only [zeroAdd, live.2.2, show err + 0 = err from BitVec.add_zero err]
  exact ⟨(status present).1, (ex.2 131 bound).1, _, .refl, rfl, rfl, rfl, rfl⟩

private theorem bypass (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632)
    (live : Live sp (r 9) regs) (flags : Inputs m sp r)
    (off : r 1 &&& 32 = 0) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 131, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 163 ∧ t.regs = regs ∧ t.fsBase = fs ∧ t.mem = m) := by
  have bp := live.2.1
  x86_block mapped
  normBp bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [flags.2.2.2.2]
  have low : (r 1).truncate 8 &&& 32 = 0 := by bv_decide
  rw [low, ite_eq_left (by decide)]
  have bound : 163 < part.size := by decide +kernel
  exact ⟨(ex.2 163 bound).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- A range outside the combined stack and any error slot. -/
def Outside (sp err a : Word) (n : Nat) : Prop :=
  DisjointRead sp 2632 a n ∧ (err ≠ 0 → DisjointRead err 4 a n)

/-- Caller reads disjoint from the verifier's writable regions are unchanged. -/
def Preserved (sp err : Word) (m heap : Memory) : Prop :=
  ∀ a n, Outside sp err a n → readLE heap a n = readLE m a n

/-- A sequence of calls preserves the same disjoint caller reads. -/
theorem Preserved.trans {later : Memory} (first : Preserved sp err m heap)
    (second : Preserved sp err heap later) : Preserved sp err m later :=
  fun a n away => (second a n away).trans (first a n away)

/-- Writing the optional status code preserves all other caller reads. -/
theorem report_preserved (m : Memory) (sp err code : Word) :
    Preserved sp err m (report m err code) := by
  intro a n gap
  unfold report
  split
  · rfl
  rename_i h
  exact (gap.2 h).read_store _ _

/-- With the witness guard initialized and SIGPUSHONLY off, the
verifier selects the witness, checks the optional store of status
one and reaches the first vector setup. -/
theorem enter (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (stack : r 4 = sp + 2632)
    (tls : UserSpan p.readable (fs + 40) 8)
    (apart : DisjointRead sp 2632 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary)
    (guard : UserSpan p.readable (base + 0x79fb18#64) 1)
    (set : (readLE m (base + 0x79fb18#64) 1).truncate 8 ≠ 0)
    (sep : DisjointRead sp 2632 (base + 0x79fb18#64) 1)
    (status : Status p sp (r 9)) (off : r 1 &&& 32 = 0)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 163 ∧ Live sp (r 9) t.regs ∧ t.fsBase = fs ∧
      Preserved sp (r 9) m t.mem ∧ Saved t.mem sp canary r ∧ Inputs t.mem sp r ∧
      readLE t.mem (sp + 1952#64) 8 = witness base (r 2)) := by
  obtain ⟨canonical, ⟨pc, rs, fl, mem, seg⟩, path, dest, live, fsEq, frame, save, args, slot⟩ :=
    start (f := f) mapped safe write stack tls apart value ex
  dsimp only at dest live fsEq frame save args slot
  subst pc seg
  have now := frame.mapped safe mapped
  have warm : (readLE mem (base + 0x79fb18#64) 1).truncate 8 ≠ 0 := by
    rw [frame _ _ sep]
    exact set
  obtain ⟨_, ⟨pc, regs, flags, heap, seg⟩, step, dest, kept, fsEq, next, saved, inputs, wit⟩ :=
    choose (f := fl) (fs := fs) now access write live guard warm save args slot ex
  dsimp only at dest kept fsEq next saved inputs wit
  subst pc seg
  have code := next.mapped safe now
  obtain ⟨_, ⟨pc, rs', f', heap', seg⟩, put, dest, same, fsEq, store⟩ :=
    initial (f := flags) (fs := fs) code kept status ex
  dsimp only at dest same fsEq store
  subst pc rs' seg heap'
  have vals : Inputs (report heap (r 9) 1) sp r := by
    simp (disch := decide) only [Inputs, report_read status]
    exact inputs
  obtain ⟨_, t, skip, endPc, same, fsEq, memEq⟩ :=
    bypass (f := f') (fs := fs) (report_mapped status code ex 1) access kept vals off ex
  refine ⟨canonical, t, ((path.trans step).trans put).trans skip, endPc, same.symm ▸ kept,
    fsEq, ?_⟩
  rw [memEq]
  refine ⟨?_, ?_, vals, ?_⟩
  · exact fun a n h => (report_preserved heap sp (r 9) 1 a n h).trans
      ((next a n h.1).trans (frame a n h.1))
  · simp (disch := decide) only [Saved, report_read status]
    exact saved
  · rw [report_read status _ _ _ _ (by decide), wit]

end BtcLean.Impl.ISA.X86.Verify
