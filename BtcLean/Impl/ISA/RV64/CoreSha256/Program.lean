import BtcLean.Impl.ISA.RV64.CoreSha256.Block
import BtcLean.Impl.ISA.RV64.CoreSha256.Helpers
import BtcLean.Impl.ISA.RV64.CoreSha256.Method
import BtcLean.Impl.ISA.RV64.WideTactic
import BtcLean.Impl.ISA.RV64.WideLoaded
import BtcLean.Impl.ISA.Core.ShaPieces

/-!
  # Core's SHA-256 functions in the RV64 program

  The four methods of `CSHA256` reach the block function through a pointer in
  the data section. They read the stack guard and, for the padding, a table.
  The program never writes any of these.

  Checked claims:
  * These facts hold after every change of writable bytes.
  * `leads_transform`: the block function compresses the blocks of its input.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Sha (chaining rounds slice)
open Wide

/-- The entry of the global offset table for the stack guard. -/
abbrev guardSlot : Word := 13650584#64

/-- The pointer to the block function. -/
abbrev transformSlot : Word := 13632640#64

/-- The table of the padding: the byte 0x80 and 63 zeros. -/
abbrev padTable : Word := 10165752#64

/-- The code and data of the hash functions in memory. `cell` is the address
of the stack guard. -/
structure Program (p : Permissions) (cell : Word) (m : Memory) : Prop where
  /-- The methods are loaded. -/
  methods : Linked p image m
  /-- The block function is loaded. -/
  transform : transformCode.Loaded p m
  /-- The pointer to the block function can be read. -/
  pointer : Shown p.readable 8 (transformSlot, 8)
  /-- It is never written. -/
  pointerFixed : Fixed p.writable (transformSlot, 8)
  /-- It leads to the block function. -/
  pointerValue : readLE m transformSlot 8 = 6691628#64
  /-- The pointer to the stack guard can be read. -/
  slot : Shown p.readable 8 (guardSlot, 8)
  /-- It is never written. -/
  slotFixed : Fixed p.writable (guardSlot, 8)
  /-- It leads to the guard. -/
  slotValue : readLE m guardSlot 8 = cell
  /-- The guard can be read. -/
  guard : Shown p.readable 8 (cell, 8)
  /-- It is never written. -/
  guardFixed : Fixed p.writable (cell, 8)
  /-- The table can be read. -/
  table : Shown p.readable 1 (padTable, 64)
  /-- It is never written. -/
  tableFixed : Fixed p.writable (padTable, 64)
  /-- The bytes of the table. -/
  tableValue : slice m padTable 64 = 0x80 :: List.replicate 63 0
  /-- The program uses the lower part of the address space. The largest one
  for user programs has 56 bits. -/
  low : ∀ x, p.readable x → x.toNat < 2 ^ 56

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r : Nat → Word}
  {n : Nat}

private theorem fixed_read (keep : Frozen p m heap) {a : Word} {n : Nat}
    (fixed : Fixed p.writable (a, n)) (small : n ≤ 2 ^ 64) : readLE heap a n = readLE m a n := by
  have same (i : Nat) (lt : i < n) : heap (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) :=
    keep _ (fixed _ (hits_offset lt))
  clear fixed
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (by omega) fun i lt => same i (by omega), same n (by omega)]

/-- The facts survive changes of writable bytes. -/
theorem Program.frozen (h : Program p cell m) (keep : Frozen p m heap) : Program p cell heap := by
  refine { h with
    methods := h.methods.frozen keep
    transform := ⟨keep.mapped h.transform.1 h.transform.2, h.transform.2⟩
    pointerValue := (fixed_read keep h.pointerFixed (by decide)).trans h.pointerValue
    slotValue := (fixed_read keep h.slotFixed (by decide)).trans h.slotValue
    tableValue := ?_ }
  rw [← h.tableValue]
  exact Core.Sha.slice_congr fun i lt => keep _ (h.tableFixed _ (hits_offset lt))

/-- The block function compresses the blocks at A1 into the state at A0. -/
theorem leads_transform (prog : Program p cell m) (cover : lib.Covers (helpers p))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 640#64, 640))
    (state : Owned p.readable p.writable 8 (r 10, 32)) (some : 0 < n) (fits : 64 * n < 2 ^ 64)
    (count : r 12 = BitVec.ofNat 64 n) (chunk : Shown p.readable 1 (r 11, 64 * n))
    (one : Apart (r 2 - 640#64, 640) (r 10, 32)) (two : Apart (r 2 - 640#64, 640) (r 11, 64 * n))
    (gap : Apart (r 10, 32) (r 11, 64 * n)) :
    Leads p lib ⟨6691628#64, r, m⟩ (Returned ⟨6691628#64, r, m⟩ [(r 2 - 640#64, 640), (r 10, 32)]
      fun _ heap => chaining heap (r 10) =
        rounds (chaining m (r 10)) (slice m (r 11) (64 * n))) := by
  have size : (r 12).toNat = n := by
    rw [count, BitVec.toNat_ofNat]
    omega
  have top : (r 2).toNat % 8 = 0 := by
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.slot, prog.slotFixed, prog.slotValue, prog.guard, prog.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  have call : TransformCall p ⟨6691628#64, r, m⟩ cell (readLE m cell 8) := by
    refine ⟨rfl, prog.transform, link, top, ⟨stack.read, stack.write⟩, state.aligned,
      ⟨state.read, state.write⟩, ?_, ?_, ⟨⟨slot.aligned, slot.read⟩, slotValue⟩,
      ⟨⟨guard.aligned, guard.read⟩, rfl⟩, ?_, ?_⟩
    · rwa [size]
    · rw [size]
      exact chunk.read
    · simp only [size]
      intro q mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> region
    · simp only [size]
      intro q mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> region
  refine Leads.of ((transform call (reverses cover)).mono fun t done => ?_)
  obtain ⟨⟨back, kept, result⟩, changes⟩ := done
  refine ⟨⟨back, kept 2 (by decide), fun j mem => kept j (.tail _ mem)⟩, changes, ?_⟩
  refine result.trans ?_
  rw [Core.Sha.argument_slice]
  congr 2
  rw [BitVec.toNat_mul, size]
  exact Nat.mod_eq_of_lt fits

end BtcLean.Impl.ISA.RV64.CoreSha256
