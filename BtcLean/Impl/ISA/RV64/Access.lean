import BtcLean.Impl.Btcd.RiscV.Execution
import BtcLean.Impl.ISA.RV64.Fetch

/-!
  # Access permissions and memory frames for RV64

  Permissions describe ordinary user memory during a call. The code cannot
  alias any writable byte. Each access must also fit without address wrap.
  This model requires natural alignment for data accesses and two-byte
  alignment for instruction fetches.

  Checked claims:
  * Every checked step is a step of the byte-fetching machine.
  * A finite checked trace preserves all bytes outside the writable region.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- Byte permissions for the duration of one sequential execution. -/
structure Permissions where
  /-- The hart may fetch instruction bytes here. -/
  executable : Word → Prop
  /-- A data load may read this byte. -/
  readable : Word → Prop
  /-- A data store may overwrite this byte. -/
  writable : Word → Prop
  /-- A fetchable byte cannot be overwritten during the call. -/
  protectedCode : ∀ p, executable p → ¬writable p

/-- The complete byte range lies in the permitted region without address wrap. -/
def Span (permit : Word → Prop) (a : Word) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ ∀ i, i < n → permit (a + BitVec.ofNat 64 i)

/-- An ordinary naturally aligned access fits in the corresponding region. -/
def DataAccess (permit : Word → Prop) (a : Word) (n : Nat) : Prop :=
  a.toNat % n = 0 ∧ Span permit a n

/-- Every data byte used by the decoded instruction has the required permission. -/
def Allowed (p : Permissions) (regs : Nat → Word) : Instruction → Prop
  | .lb _ a v => DataAccess p.readable (reg regs a + v) 1
  | .lw _ a v => DataAccess p.readable (reg regs a + v) 4
  | .lrDaq _ a => DataAccess p.readable (reg regs a) 8
  | .load _ a n v => DataAccess p.readable (reg regs a + v) n
  | .sb a _ v => DataAccess p.writable (reg regs a + v) 1
  | .sh a _ v => DataAccess p.writable (reg regs a + v) 2
  | .sw a _ v => DataAccess p.writable (reg regs a + v) 4
  | .sd a _ v => DataAccess p.writable (reg regs a + v) 8
  | _ => True

/-- A checked step requires an aligned fetch, an executable range, a successful
decode and permission for every data access before committing the effect. -/
def CheckedStep (p : Permissions) (s t : State) : Prop :=
  s.pc.toNat % 2 = 0 ∧ ∃ op n, fetch s = some (op, n) ∧
    Span p.executable s.pc n ∧ Allowed p s.regs op ∧ execute op n s = t

/-- A finite sequence of permission-checked steps. -/
abbrev CheckedTrace (p : Permissions) := Relation.ReflTransGen (CheckedStep p)

/-- A step with the access obligations discharged has the ordinary machine effect. -/
theorem CheckedStep.step_eq {p : Permissions} {s t : State}
    (h : CheckedStep p s t) : step s = some t := by
  obtain ⟨_, op, n, dec, _, _, rfl⟩ := h
  rw [step_eq_fetch, dec]
  rfl

/-- A subrange of a permitted range inherits its permissions and cannot wrap. -/
theorem Span.field {permit : Word → Prop} {a : Word} {n : Nat}
    (h : Span permit a n) (off count : Nat) (fits : off + count ≤ n) :
    Span permit (a + BitVec.ofNat 64 off) count := by
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact le_trans (Nat.add_le_add_right
      (le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)) _)
      (by have := h.1; omega)
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.2 (off + i) (by omega)

/-- An executable mapping at an even PC supplies all fetch permissions for
a decoded instruction. The remaining obligation is its data access. -/
theorem checked_of_decodeAt {p : Permissions} {base : Word} {code : Array (BitVec 8)}
    {m : Memory} {r : Nat → Word} {off n : Nat} {op : Instruction}
    (mapped : Text.Mapped base code m) (ex : Span p.executable base code.size)
    (pc : (base + BitVec.ofNat 64 off).toNat % 2 = 0)
    (dec : decodeAt code off = some (op, n)) (allowed : Allowed p r op) :
    CheckedStep p ⟨base + BitVec.ofNat 64 off, r, m⟩
      (execute op n ⟨base + BitVec.ofNat 64 off, r, m⟩) :=
  ⟨pc, op, n, fetch_of_decodeAt mapped (by have := ex.1; omega) dec r,
   ex.field off n (decodeAt_bounds dec).2, allowed, rfl⟩

/-- A store whose bytes are all permitted leaves an unowned byte unchanged. -/
theorem Span.store_outside {permit : Word → Prop} {a x : Word} {n : Nat}
    (h : Span permit a n) (out : ¬permit x) (m : Memory) (v : Word) :
    storeLE n m a v x = m x := by
  have outside : ¬ (x - a).toNat < n := by
    intro within
    have mem := h.2 _ within
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a,
      BitVec.sub_add_cancel] at mem
    exact out mem
  exact ite_eq_right outside

/-- The execution of an allowed instruction preserves every non-writable byte. -/
theorem Allowed.frame {p : Permissions} {s : State} {op : Instruction} (n : Nat)
    (h : Allowed p s.regs op) {x : Word} (out : ¬p.writable x) :
    (execute op n s).mem x = s.mem x := by
  cases op <;> try rfl
  all_goals
    simp only [Allowed, DataAccess] at h
    exact h.2.store_outside out _ _

/-- Any finite checked execution is a finite execution of the original machine. -/
theorem CheckedTrace.reaches {p : Permissions} {s t : State} (h : CheckedTrace p s t) :
    Reaches s t := by
  induction h with
  | refl => exact .refl
  | tail _ last ih => exact ih.tail last.step_eq

/-- A finite checked execution leaves the entire caller frame outside the
writable region unchanged. -/
theorem CheckedTrace.frame {p : Permissions} {s t : State} (h : CheckedTrace p s t)
    {x : Word} (out : ¬p.writable x) : t.mem x = s.mem x := by
  induction h with
  | refl => rfl
  | tail _ last ih =>
    obtain ⟨_, op, n, _, _, ok, rfl⟩ := last
    exact (Allowed.frame n ok out).trans ih

/-- A checked trace preserves a mapped function whose entire range is executable. -/
theorem CheckedTrace.mapped {p : Permissions} {s t : State} (h : CheckedTrace p s t)
    {base : Word} {code : Array (BitVec 8)} (hm : Text.Mapped base code s.mem)
    (ex : Span p.executable base code.size) : Text.Mapped base code t.mem := by
  intro i hi
  exact (h.frame (p.protectedCode _ (ex.2 i hi))).trans (hm i hi)

end BtcLean.Impl.ISA.RV64
