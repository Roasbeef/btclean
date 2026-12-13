import SailCheck

/-!
  # Finality returns in lockstep with RV64 Sail

  Restrict only the executable bytes for these two leaf functions. This
  gives a finite set of halfword-aligned PCs, including the high half of
  each 32-bit instruction. Check the effects even at these extra offsets
  whenever the local decoder succeeds. The separate linear scan still
  requires exact operation and width agreement at every instruction.

  Checked claims:
  * Each permission-checked step inside a finality image retires in Sail
    with the same PC, register file and shared memory.
  * All three RV64 layouts return the Lean lock-time result after a finite
    trace of these paired steps, including the return instruction.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.FinalityImages
open LeanRV64D LeanRV64D.Functions

-- Two high halfwords in the Go function encode C.NOP hints. The local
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

private noncomputable def everyHalfword (code : Array (BitVec 8)) (off : Nat) : Nat → Bool
  | 0 => decide (code.size ≤ off)
  | fuel + 1 =>
    let ok := match decodeAt code off with
      | none => true
      | some (op, n) => decide (sailAt code off = some (canonical op, n))
    ok && everyHalfword code (off + 2) fuel

set_option maxRecDepth 32768 in
private theorem btcd_fetches : everyHalfword btcdRV64 0 81 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem core_fetches : everyHalfword coreRV64 0 57 = true := by decide +kernel

private theorem every_at {code : Array (BitVec 8)} {start fuel off n : Nat} {op : Instruction}
    (check : everyHalfword code start fuel = true)
    (even : start % 2 = off % 2) (le : start ≤ off)
    (dec : decodeAt code off = some (op, n)) :
    sailAt code off = some (canonical op, n) := by
  induction fuel generalizing start with
  | zero =>
    have := decodeAt_bounds dec
    simp only [everyHalfword, decide_eq_true_eq] at check
    omega
  | succ k ih =>
    rw [everyHalfword, Bool.and_eq_true] at check
    by_cases eq : start = off
    · subst start
      simpa only [dec, decide_eq_true_eq] using check.1
    · exact ih check.2 (by omega) (by omega)

private def withinText (p : Permissions) (base : Word) (len : Nat) : Permissions :=
  { p with
    executable := fun x => p.executable x ∧ base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + len
    protectedCode := fun x hx => p.protectedCode x hx.1 }

private theorem restricted {base : Word} {len : Nat} {p : Permissions}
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
  have sail := every_at cert (by omega) (Nat.zero_le off) dec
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

private theorem paired_return {p : Permissions} {base : Word} {code : Array (BitVec 8)}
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

open BtcLean.Impl.Btcd

/-- For each represented Go call the finality verdict, live registers and
exact spill agree with the specification on a finite trace of paired steps. -/
def PairedFinalityAt (addr : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (p : Permissions) (body : TxBody) (ctx : TxContext) (clock : LockTimeClock)
    (r : Nat → Word) (m : Memory),
    UserRAM p → Text.Mapped addr code m → Apart (r 2 + 40) addr code.size →
    ∀ heap : Heap m (r 2 + 40) (r 10) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)),
    TextAccess p addr code.size → Span p.writable (r 2 + 40) 8 →
    FinalityAccess (DataAccess p.readable) heap → r 1 &&& ~~~1 = r 1 →
    ((r 11).truncate 32).toInt = (ctx.height : Int) →
    (unixSecondsOfWords (r 12) (r 13)).toInt = (ctx.timeFor clock : Int) →
    PairedReturn p addr code ⟨addr, r, m⟩ (Returned r (store64 m (r 2 + 40) (r 14))
      (body.isLockTimeSatisfied clock ctx))

private theorem paired_btcd {addr : Word} (proved : CheckedFinalityAt addr btcdRV64) :
    PairedFinalityAt addr btcdRV64 := by
  intro p body ctx clock r m ramOK mapped apart heap ex spill access ra ht tm
  exact paired_return btcd_fetches ramOK ex mapped
    (proved (withinText p addr btcdRV64.size) body ctx clock r m mapped apart heap
      (restricted ex) spill access ra ht tm)

/-- Sail and the local machine agree from entry through the return on
the original release and fork layouts of the linked Go finality code. -/
theorem paired_both_layouts :
    PairedFinalityAt entry image ∧ PairedFinalityAt btcdRV64Entry btcdRV64 := by
  obtain ⟨release, fork⟩ := checked_both_layouts
  rw [← same_finality_bytes.1] at release ⊢
  exact ⟨paired_btcd release, paired_btcd fork⟩

/-- The pinned RV64 Core finality helper returns the lock-time verdict
through paired steps, restoring the stack pointer and link, preserving
the specified registers and making exactly the two stack stores. -/
theorem paired_isFinalTx (p : Permissions) (bias : Word)
    (body : TxBody) (ctx : TxContext)
    (clock : LockTimeClock) (r : Nat → Word) (m : Memory) (height : BitVec 32)
    (ramOK : UserRAM p)
    (mapped : Text.Mapped (bias + coreRV64Entry) coreRV64 m)
    (apart : DisjointRead (r 2 + (-32)) 32 (bias + coreRV64Entry) coreRV64.size)
    (guard : DisjointRead (r 2 + (-32)) 32
      (CoreFinality.guardAddress (bias + coreRV64Entry) m) 8)
    (heap : Core.Heap m (r 2 + (-32)) 32 (r 10) body.lockTime.toBitVec
      (body.inputs.val.map (·.sequence.toBitVec)))
    (ra : r 1 &&& ~~~1 = r 1) (abi : r 11 = BitVec.ofInt 64 height.toInt)
    (access : CoreFinality.Access p (bias + coreRV64Entry) r m
      (body.inputs.val.map (·.sequence.toBitVec)))
    (heightRep : height.toInt = (ctx.height : Int))
    (timeRep : (r 12).toInt = (ctx.timeFor clock : Int)) :
    PairedReturn p (bias + coreRV64Entry) coreRV64 ⟨bias + coreRV64Entry, r, m⟩
      (CoreFinality.Returned r (CoreFinality.stores (bias + coreRV64Entry) r m)
        (body.isLockTimeSatisfied clock ctx)) := by
  obtain ⟨slot, rd, save, restore, spill, check, tx, ex⟩ := access
  apply paired_return core_fetches ramOK ex mapped
  exact CoreFinality.checked_isFinalTx _ bias body ctx clock r m height mapped apart guard
    heap ra abi ⟨slot, rd, save, restore, spill, check, tx, restricted ex⟩ heightRep timeRep

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_both_layouts
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_isFinalTx

end BtcLean.Impl.ISA.RV64.SailCheck
