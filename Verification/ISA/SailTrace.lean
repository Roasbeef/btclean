import SailCheck

/-!
  # Paired RV64 traces on a mapped image

  Restrict executable bytes to a single image while retaining all data
  permissions. Check every halfword where the local decoder succeeds.
  This covers the upper halves of 32-bit instructions too. The separate
  linear checks still require exact operation and width agreement at
  every ordinary instruction boundary.

  Checked claims:
  * Restricting execution to the image preserves its text access.
  * On ordinary user RAM, each authorized step retires in Sail with
    the same PC, registers and memory, given an aligned successor.
  * The pairing extends to the final return instruction.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open LeanRV64D LeanRV64D.Functions

-- C.NOP hints may appear inside a 32-bit instruction. The local
-- decoder keeps their immediates. Sail discards them on retirement.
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

private noncomputable def halfwords (bs : List (BitVec 8)) : Nat → Bool
  | 0 => bs.isEmpty
  | fuel + 1 =>
    let chunk := (bs.take 4).toArray
    let ok := match decodeAt chunk 0 with
      | none => true
      | some (op, n) => decide (sailAt chunk 0 = some (canonical op, n))
    ok && halfwords (bs.drop 2) fuel

/-- Sail agrees at every decodable halfword in the indicated suffix.
Checking four-byte windows keeps kernel reduction linear in the image. -/
noncomputable def everyHalfword (code : Array (BitVec 8)) (off fuel : Nat) : Bool :=
  halfwords (code.toList.drop off) fuel

private theorem every_at {code : Array (BitVec 8)} {start fuel off n : Nat} {op : Instruction}
    (fits : code.size ≤ 2 ^ 64) (check : everyHalfword code start fuel = true)
    (even : start % 2 = off % 2) (le : start ≤ off)
    (dec : decodeAt code off = some (op, n)) :
    sailAt code off = some (canonical op, n) := by
  unfold everyHalfword at check
  induction fuel generalizing start with
  | zero =>
    have := decodeAt_bounds dec
    rw [halfwords, List.isEmpty_iff, List.drop_eq_nil_iff, Array.length_toList] at check
    omega
  | succ k ih =>
    rw [halfwords, Bool.and_eq_true] at check
    by_cases eq : start = off
    · subst start
      have h := check.1
      change (match decodeAt (window code off) 0 with
        | none => true
        | some (op, n) => decide (sailAt (window code off) 0 = some (canonical op, n))) = true at h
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


#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_return

end BtcLean.Impl.ISA.RV64.SailCheck
