import SailCheck
import BtcLean.Impl.ISA.RV64.Block

/-!
  # Paired RV64 traces on a mapped image

  Restrict executable bytes to a single image while retaining all data
  permissions. Check every halfword where the local decoder succeeds.
  This covers the upper halves of 32-bit instructions too. The separate
  linear checks still require exact operation and width agreement at
  every ordinary instruction boundary.

  Checked claims:
  * Adjacent halfword checks certify the entire image.
  * Restricting execution to the image preserves its text access.
  * On ordinary user RAM, each authorized step retires in Sail with
    the same PC, registers and memory, given an aligned successor.
  * The pairing includes the return instruction. The final halfword
    also suffices for a fetch check where executable images touch.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open LeanRV64D LeanRV64D.Functions

-- C.NOP hints may appear inside a 32-bit instruction. The local
-- decoder keeps their immediates. Sail discards them on retirement.
-- Try the exact operands first. C.LI to x0 expands to an ADDI
-- with its immediate intact, even though the write has no effect.
private def canonical : Instruction → Instruction
  | .addi 0 0 _ => .addi 0 0 0
  | op => op

private theorem canonical_execute (op : Instruction) (n : Nat) (s : State) :
    BtcLean.Impl.Btcd.RiscV.execute (canonical op) n s =
      BtcLean.Impl.Btcd.RiscV.execute op n s := by
  unfold canonical
  split <;> rfl

private theorem canonical_allowed (p : Permissions) (r : Nat → Word) (op : Instruction)
    (allowed : Allowed p r op) : Allowed p r (canonical op) := by
  unfold canonical
  split
  · trivial
  · exact allowed

private noncomputable def halfwords (complete : Bool) (bs : List (BitVec 8)) : Nat → Bool
  | 0 => if complete then bs.isEmpty else true
  | fuel + 1 =>
    let chunk := (bs.take 4).toArray
    let ok := match decodeAt chunk 0 with
      | none => true
      | some (op, n) => decide (sailAt chunk 0 = some (op, n) ∨
        sailAt chunk 0 = some (canonical op, n))
    ok && halfwords complete (bs.drop 2) fuel

/-- Sail agrees at every decodable halfword in the indicated suffix.
Checking four-byte windows keeps kernel reduction linear in the image. -/
noncomputable def everyHalfword (code : Array (BitVec 8)) (off fuel : Nat) : Bool :=
  halfwords true (code.toList.drop off) fuel

/-- Check a run of halfword starts, including bytes of the following
parcel when a four-byte instruction crosses the split. -/
noncomputable def halfwordRange (code : Array (BitVec 8)) (off fuel : Nat) : Bool :=
  halfwords false (code.toList.drop off) fuel

/-- Checks of shorter ranges certify the same suffix. Only the last
range may discharge the final exhaustion check. -/
theorem halfword_join {code : Array (BitVec 8)} {off n m : Nat}
    (head : halfwordRange code off n = true)
    (tail : everyHalfword code (off + n * 2) m = true) :
    everyHalfword code off (n + m) = true := by
  unfold halfwordRange at head
  unfold everyHalfword at tail ⊢
  induction n generalizing off with
  | zero => simpa using tail
  | succ n ih =>
    rw [halfwords, Bool.and_eq_true] at head
    rw [Nat.succ_add, halfwords, Bool.and_eq_true]
    refine ⟨head.1, ?_⟩
    rw [List.drop_drop] at head ⊢
    exact ih head.2 (by rwa [show off + 2 + n * 2 = off + (n + 1) * 2 by omega])

private theorem every_at {code : Array (BitVec 8)} {start fuel off n : Nat} {op : Instruction}
    (fits : code.size ≤ 2 ^ 64) (check : everyHalfword code start fuel = true)
    (even : start % 2 = off % 2) (le : start ≤ off)
    (dec : decodeAt code off = some (op, n)) :
    sailAt code off = some (op, n) ∨ sailAt code off = some (canonical op, n) := by
  unfold everyHalfword at check
  induction fuel generalizing start with
  | zero =>
    have := decodeAt_bounds dec
    rw [halfwords, ite_eq_left rfl, List.isEmpty_iff, List.drop_eq_nil_iff,
      Array.length_toList] at check
    omega
  | succ k ih =>
    rw [halfwords, Bool.and_eq_true] at check
    by_cases eq : start = off
    · subst start
      have h := check.1
      change (match decodeAt (window code off) 0 with
        | none => true
        | some (op, n) => decide (sailAt (window code off) 0 = some (op, n) ∨
            sailAt (window code off) 0 = some (canonical op, n))) = true at h
      simpa only [decode_window fits, sailAt_window, dec, decide_eq_true_eq] using h
    · rw [List.drop_drop] at check
      exact ih check.2 (by omega) (by omega)

/-- Permit fetches only inside the selected executable interval.
The readable and writable byte predicates stay unchanged. -/
def withinText (p : Permissions) (base : Word) (len : Nat) : Permissions :=
  { p with
    executable := fun x => p.executable x ∧ base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + len
    protectedCode := fun x hx => p.protectedCode x hx.1 }

/-- The original image can still execute under the restricted permissions. -/
theorem restricted {base : Word} {len : Nat} {p : Permissions}
    (h : TextAccess p base len) : TextAccess (withinText p base len) base len := by
  refine ⟨h.1, h.2.1, fun i hi => ⟨h.2.2 i hi, ?_⟩⟩
  have := h.2.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem fetch_width {s : State} {op : Instruction} {n : Nat}
    (dec : fetch s = some (op, n)) : n = 2 ∨ n = 4 := by
  simp only [fetch] at dec
  split at dec <;> simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec <;>
    obtain ⟨_, _, _, rfl⟩ := dec <;> simp

private theorem decode_of_fetch {base : Word} {code : Array (BitVec 8)} {m : Memory}
    {off n : Nat} {op : Instruction} {r : Nat → Word}
    (mapped : Text.Mapped base code m) (fits : code.size ≤ 2 ^ 64)
    (bound : off + n ≤ code.size)
    (dec : fetch ⟨base + BitVec.ofNat 64 off, r, m⟩ = some (op, n)) :
    decodeAt code off = some (op, n) := by
  have wid := fetch_width dec
  have lo : off + 2 ≤ code.size := by omega
  simp only [fetch, read_image mapped fits off 2 lo] at dec
  simp only [decodeAt, lo, ↓reduceIte, imageWord]
  split at dec
  · rename_i full
    have size : n = 4 := by
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec
      obtain ⟨_, _, _, rfl⟩ := dec
      rfl
    have hi : off + 4 ≤ code.size := by omega
    simp only [full, hi, ↓reduceIte]
    rw [read_image mapped fits off 4 hi] at dec
    exact dec
  · rename_i short
    simp only [short, ↓reduceIte]
    exact dec

private theorem offset_of_fetch {base : Word} {code : Array (BitVec 8)}
    {s : State} {op : Instruction} {n : Nat} {p : Permissions}
    (ex : TextAccess p base code.size)
    (mapped : Text.Mapped base code s.mem) (aligned : s.pc.toNat % 2 = 0)
    (dec : fetch s = some (op, n))
    (span : Span (withinText p base code.size).executable s.pc n) :
    ∃ off : Nat, s.pc = base + BitVec.ofNat 64 off ∧ off % 2 = 0 ∧
      decodeAt code off = some (op, n) := by
  have wid := fetch_width dec
  have first := (span.2 0 (by omega)).2.1
  have last := (span.2 (n - 1) (by omega)).2.2
  have nowrap := span.1
  have even := ex.1
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at first last
  let off := s.pc.toNat - base.toNat
  have pc : s.pc = base + BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    dsimp [off]
    omega
  refine ⟨off, pc, by dsimp [off]; omega, ?_⟩
  apply decode_of_fetch (r := s.regs) mapped (by have := ex.2.1; omega) (by dsimp [off]; omega)
  rw [← pc]
  exact dec

/-- The local machine checks all accesses and Sail retires the same
instruction from a mapped image at the actual PC, producing the same state. -/
def PairedStep (p : Permissions) (base : Word) (code : Array (BitVec 8)) (s t : State) : Prop :=
  CheckedStep p s t ∧ Text.Mapped base code s.mem ∧
    ∃ off : Nat, s.pc = base + BitVec.ofNat 64 off ∧ off < code.size ∧
      sailStep code off s = some (RETIRE_SUCCESS, t)

/-- A finite sequence of paired steps ends in a paired return instruction
and establishes the complete caller postcondition. -/
def PairedReturn (p : Permissions) (base : Word) (code : Array (BitVec 8))
    (s : State) (post : State → Prop) : Prop :=
  ∃ before after, Relation.ReflTransGen (PairedStep p base code) s before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧
    PairedStep p base code before after ∧ post after

private theorem paired {p : Permissions} {base : Word} {code : Array (BitVec 8)}
    {s t : State} {fuel : Nat} (cert : everyHalfword code 0 fuel = true)
    (ramOK : UserRAM p) (ex : TextAccess p base code.size)
    (mapped : Text.Mapped base code s.mem)
    (h : CheckedStep (withinText p base code.size) s t) (next : t.pc.toNat % 2 = 0) :
    PairedStep p base code s t := by
  obtain ⟨aligned, op, n, fetched, span, allowed, rfl⟩ := h
  obtain ⟨off, pc, even, dec⟩ := offset_of_fetch ex mapped aligned fetched span
  have allowed' : Allowed p s.regs op :=
    allowed.mono ⟨fun _ h => h.1, fun _ h => h, fun _ h => h⟩
  refine ⟨⟨aligned, op, n, fetched, span.mono (fun _ h => h.1), allowed', rfl⟩,
    mapped, off, pc, by have := decodeAt_bounds dec; omega, ?_⟩
  have sail := every_at (by have := ex.2.1; omega) cert (by omega) (Nat.zero_le off) dec
  rcases sail with same | sail
  · exact sailStep_agrees s same ⟨p, ramOK, allowed'⟩ next
  have eq := canonical_execute op n s
  exact eq ▸ sailStep_agrees s sail ⟨p, ramOK, canonical_allowed p s.regs op allowed'⟩
    (by rw [eq]; exact next)

private theorem paired_trace {p : Permissions} {base : Word} {code : Array (BitVec 8)}
    {s t : State} {fuel : Nat} (cert : everyHalfword code 0 fuel = true)
    (ramOK : UserRAM p) (ex : TextAccess p base code.size)
    (mapped : Text.Mapped base code s.mem)
    (h : CheckedTrace (withinText p base code.size) s t) (next : t.pc.toNat % 2 = 0) :
    Relation.ReflTransGen (PairedStep p base code) s t := by
  induction h with
  | refl => exact .refl
  | tail path last ih =>
    exact (ih last.1).tail
      (paired cert ramOK ex (CheckedTrace.mapped path mapped (restricted ex).2) last next)

private theorem mask_even (x : Word) : (x &&& ~~~1).toNat % 2 = 0 := by
  have eq : (x &&& ~~~1) % 2 = 0 := by bv_decide
  have := congrArg BitVec.toNat eq
  rw [BitVec.toNat_umod] at this
  exact this

/-- A checked return inside a certified image has a paired Sail
execution with the same final state and caller postcondition. -/
theorem paired_return {p : Permissions} {base : Word} {code : Array (BitVec 8)}
    {s : State} {post : State → Prop} {fuel : Nat} (cert : everyHalfword code 0 fuel = true)
    (ramOK : UserRAM p) (ex : TextAccess p base code.size) (mapped : Text.Mapped base code s.mem)
    (h : Returns (withinText p base code.size) s post) : PairedReturn p base code s post := by
  obtain ⟨before, after, path, ⟨width, ret⟩, last, result⟩ := h
  refine ⟨before, after, paired_trace cert ramOK ex mapped path last.1, ⟨width, ret⟩,
    paired cert ramOK ex (path.mapped mapped (restricted ex).2) last ?_, result⟩
  obtain ⟨_, op, n, stepDec, _, _, rfl⟩ := last
  rw [ret] at stepDec
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj stepDec)
  exact mask_even _

/-- Restrict instruction fetch to the union of a family of mapped
images without changing the readable or writable data addresses. -/
def withinImages (p : Permissions) (images : Word → Array (BitVec 8) → Prop) : Permissions :=
  { p with
    executable := fun x => ∃ base code, images base code ∧
      (withinText p base code.size).executable x
    protectedCode := by
      rintro x ⟨_, _, _, access⟩
      exact p.protectedCode x access.1 }

/-- Distinct images have enough space between them that a two- or
four-byte fetch cannot straddle the two intervals. -/
def Separated (images : Word → Array (BitVec 8) → Prop) : Prop :=
  ∀ a left b right, images a left → images b right →
    (a = b ∧ left = right) ∨ a.toNat + left.size + 3 ≤ b.toNat ∨
      b.toNat + right.size + 3 ≤ a.toNat

/-- A paired step can belong to any one image in the family. -/
def PairedIn (p : Permissions) (images : Word → Array (BitVec 8) → Prop) (s t : State) : Prop :=
  ∃ base code, images base code ∧ PairedStep p base code s t

/-- One finite paired execution may transfer control across the
family of images before the final paired return to the caller. -/
def PairedReturnIn (p : Permissions) (images : Word → Array (BitVec 8) → Prop)
    (s : State) (post : State → Prop) : Prop :=
  ∃ before after, Relation.ReflTransGen (PairedIn p images) s before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧
    PairedIn p images before after ∧ post after

variable {p : Permissions} {images : Word → Array (BitVec 8) → Prop} {s t : State}

/-- Each individual image remains executable under the family restriction. -/
theorem member_access {base : Word} {code : Array (BitVec 8)}
    (mem : images base code) (ex : TextAccess p base code.size) :
    TextAccess (withinImages p images) base code.size :=
  ⟨ex.1, (restricted ex).2.mono (fun _ x => ⟨base, code, mem, x⟩)⟩

/-- Distinct images have at least one byte between them. The gap
between Next and the concatstring4 trampoline is two bytes. -/
def Gapped (images : Word → Array (BitVec 8) → Prop) : Prop :=
  ∀ a left b right, images a left → images b right →
    (a = b ∧ left = right) ∨ a.toNat + left.size < b.toNat ∨
      b.toNat + right.size < a.toNat

/-- An instruction that starts in an image cannot fetch beyond it.
Either the first byte past the image is inaccessible or a fetch at
the final halfword must be a two-byte instruction. -/
def ClosedImages (images : Word → Array (BitVec 8) → Prop) : Prop :=
  ∀ a code, images a code →
    (∀ b bytes, images b bytes →
      a.toNat + code.size < b.toNat ∨ b.toNat + bytes.size ≤ a.toNat + code.size) ∨
    (code.size % 2 = 0 ∧ imageWord code (code.size - 2) 2 % 4 ≠ 3)

/-- Separated images are closed even when their final halfwords could
begin four-byte instructions. -/
theorem Gapped.closed (gap : Gapped images) : ClosedImages images := by
  intro a code part
  left
  intro b bytes other
  rcases gap a code b bytes part other with ⟨rfl, rfl⟩ | before | after <;> omega

/-- Each member is executable, mapped and certified on every halfword
at the start of a checked segment. -/
def Loaded (p : Permissions) (images : Word → Array (BitVec 8) → Prop) (m : Memory) : Prop :=
  ∀ a code, images a code → TextAccess p a code.size ∧
    Text.Mapped a code m ∧ ∃ fuel, everyHalfword code 0 fuel = true


private theorem shortLast {a : Word} {code : Array (BitVec 8)} {n : Nat} {op : Instruction}
    (ex : TextAccess p a code.size) (mapped : Text.Mapped a code s.mem)
    (even : code.size % 2 = 0) (short : imageWord code (code.size - 2) 2 % 4 ≠ 3)
    (aligned : s.pc.toNat % 2 = 0) (dec : fetch s = some (op, n))
    (lo : a.toNat ≤ s.pc.toNat) (hi : s.pc.toNat < a.toNat + code.size) :
    s.pc.toNat + n ≤ a.toNat + code.size := by
  by_contra crosses
  have width := fetch_width dec
  have fits := ex.2.1
  have base := ex.1
  have off : s.pc = a + BitVec.ofNat 64 (code.size - 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [fetch, off, read_image mapped (by omega) (code.size - 2) 2 (by omega)] at dec
  unfold imageWord at short
  rw [ite_eq_right short] at dec
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec
  obtain ⟨_, _, _, rfl⟩ := dec
  omega

private theorem singleImage (closed : ClosedImages images)
    (loaded : Loaded p images s.mem)
    (h : CheckedStep (withinImages p images) s t) :
    ∃ base code, images base code ∧ CheckedStep (withinText p base code.size) s t := by
  obtain ⟨align, op, n, dec, span, allowed, done⟩ := h
  have width := fetch_width dec
  have first := span.2 0 (by omega)
  rw [show s.pc + BitVec.ofNat 64 0 = s.pc from BitVec.add_zero _] at first
  obtain ⟨base, code, mem, _, start, stop⟩ := first
  have nowrap := span.1
  have last : s.pc.toNat + n ≤ base.toNat + code.size := by
    rcases closed base code mem with separate | ⟨even, short⟩
    · by_contra bad
      obtain ⟨addr, bytes, src, _, lo, high⟩ :=
        span.2 (base.toNat + code.size - s.pc.toNat) (by omega)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at lo high
      rcases separate addr bytes src with below | above <;> omega
    obtain ⟨ex, mapped, _⟩ := loaded base code mem
    exact shortLast ex mapped even short align dec start stop
  refine ⟨base, code, mem, align, op, n, dec, ⟨span.1, ?_⟩, ?_, done⟩
  · intro i hi
    obtain ⟨_, _, _, exec, _⟩ := span.2 i hi
    refine ⟨exec, ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · cases op <;> exact allowed

/-- The mapped instruction bytes survive every checked prefix. -/
theorem Loaded.after (loaded : Loaded p images s.mem)
    (path : CheckedTrace (withinImages p images) s t) : Loaded p images t.mem := by
  intro a code mem
  obtain ⟨ex, mapped, cert⟩ := loaded a code mem
  exact ⟨ex, path.mapped mapped (member_access mem ex).2, cert⟩

private theorem paired_one (ramOK : UserRAM p) (closed : ClosedImages images)
    (loaded : Loaded p images s.mem) (one : CheckedStep (withinImages p images) s t)
    (even : t.pc.toNat % 2 = 0) : PairedIn p images s t := by
  obtain ⟨base, code, mem, localStep⟩ := singleImage closed loaded one
  obtain ⟨ex, mapped, fuel, cert⟩ := loaded base code mem
  exact ⟨base, code, mem, paired cert ramOK ex mapped localStep even⟩

/-- The checked segment up to an aligned endpoint retires with the
same machine states in Sail. The endpoint may be a runtime entry. -/
theorem paired_segment_closed (ramOK : UserRAM p) (closed : ClosedImages images)
    (loaded : Loaded p images s.mem) (path : CheckedTrace (withinImages p images) s t)
    (even : t.pc.toNat % 2 = 0) : Relation.ReflTransGen (PairedIn p images) s t := by
  induction path with
  | refl => exact .refl
  | tail path last ih =>
    exact (ih last.1).tail (paired_one ramOK closed (loaded.after path) last even)

/-- The final segment includes the paired return even when execution
jumps between adjacent images with a short last halfword. -/
theorem paired_end_closed {post : State → Prop} (ramOK : UserRAM p) (closed : ClosedImages images)
    (loaded : Loaded p images s.mem) (h : Returns (withinImages p images) s post) :
    PairedReturnIn p images s post := by
  obtain ⟨before, after, path, ⟨width, ret⟩, last, result⟩ := h
  refine ⟨before, after, paired_segment_closed ramOK closed loaded path last.1, ⟨width, ret⟩,
    paired_one ramOK closed (loaded.after path) last ?_, result⟩
  obtain ⟨_, op, n, stepDec, _, _, rfl⟩ := last
  rw [ret] at stepDec
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj stepDec)
  exact mask_even _

/-- The checked segment up to an aligned endpoint retires with the
same machine states in Sail. The endpoint may be a runtime entry. -/
theorem paired_segment (ramOK : UserRAM p) (gap : Gapped images)
    (loaded : Loaded p images s.mem) (path : CheckedTrace (withinImages p images) s t)
    (even : t.pc.toNat % 2 = 0) : Relation.ReflTransGen (PairedIn p images) s t :=
  paired_segment_closed ramOK gap.closed loaded path even

/-- The final segment includes the paired return even when execution
jumps between images separated by a single byte. -/
theorem paired_end {post : State → Prop} (ramOK : UserRAM p) (gap : Gapped images)
    (loaded : Loaded p images s.mem) (h : Returns (withinImages p images) s post) :
    PairedReturnIn p images s post :=
  paired_end_closed ramOK gap.closed loaded h

/-- The paired return theorem also holds across a family of separate
images. Each retained mapping follows from the checked trace prefix. -/
theorem paired_images {post : State → Prop} (ramOK : UserRAM p) (sep : Separated images)
    (loaded : ∀ a code, images a code → TextAccess p a code.size ∧
      Text.Mapped a code s.mem ∧ ∃ fuel, everyHalfword code 0 fuel = true)
    (h : Returns (withinImages p images) s post) : PairedReturnIn p images s post := by
  apply paired_end ramOK _ loaded h
  intro a left b right ha hb
  rcases sep a left b right ha hb with same | before | after
  · exact .inl same
  all_goals exact .inr (by omega)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.halfword_join
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.Gapped.closed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_segment_closed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_end_closed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_segment
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_end
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_images
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_return

end BtcLean.Impl.ISA.RV64.SailCheck
