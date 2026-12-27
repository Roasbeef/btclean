import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.X86.CoreSha256.Block
import BtcLean.Impl.ISA.X86.CoreSha256.Helpers
import BtcLean.Impl.ISA.X86.CoreShaService
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # Core's SHA-256 functions in the x86-64 program

  The four methods of `CSHA256` reach the block function through a pointer in
  the data section. They read the stack guard, the initial words and, for the
  padding, a table. The program never writes any of these.

  The loader sets the pointer to the portable block function. Core changes it
  at the start on a processor with SHA or AVX2 instructions. The proofs are about the
  value of the loader.

  Checked claims:
  * These facts hold after every change of writable bytes.
  * `leads_transform`: the block function compresses the blocks of its input.
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Sha (chaining rounds slice)
open Wide

/-- The linked address and code of each function. -/
def image : CoreSha.Service → CodeImage
  | .construct => ⟨coreAMD64Sha256CtorBase, coreAMD64Sha256Ctor⟩
  | .write => ⟨coreAMD64Sha256WriteBase, coreAMD64Sha256Write⟩
  | .finalize => ⟨coreAMD64Sha256FinalizeBase, coreAMD64Sha256Finalize⟩
  | .reset => ⟨coreAMD64Sha256ResetBase, coreAMD64Sha256Reset⟩
  | .count => ⟨coreAMD64WriteCompactSizeBase, coreAMD64WriteCompactSize⟩
  | .output => ⟨coreAMD64OutputWriterBase, coreAMD64OutputWriter⟩

/-- The pointer to the block function. -/
abbrev transformSlot : Word := 16524872#64

/-- The eight initial words. -/
abbrev initialWords : Word := 13149696#64

/-- The table of the padding: the byte 0x80 and 63 zeros. -/
abbrev padTable : Word := 13148384#64

/-- The code and data of the hash functions in memory. The stack guard is 40
bytes behind the thread base `fs`. -/
structure Program (p : Permissions) (fs : Word) (m : Memory) : Prop where
  /-- The methods are loaded. -/
  methods : Linked p image m
  /-- The block function is loaded. -/
  transform : transformCode.Loaded (user p) m
  /-- The pointer to the block function can be read. -/
  pointer : Shown (reads p) 8 (transformSlot, 8)
  /-- It is never written. -/
  pointerFixed : Fixed (writes p) (transformSlot, 8)
  /-- It leads to the block function. -/
  pointerValue : readLE m transformSlot 8 = 8660928#64
  /-- The initial words can be read. -/
  initial : Shown (reads p) 16 (initialWords, 32)
  /-- They are never written. -/
  initialFixed : Fixed (writes p) (initialWords, 32)
  /-- The first two words. -/
  initial0 : readLE m initialWords 8 = 0xbb67ae856a09e667#64
  /-- The next two words. -/
  initial8 : readLE m (initialWords + 8#64) 8 = 0xa54ff53a3c6ef372#64
  /-- The next two words. -/
  initial16 : readLE m (initialWords + 16#64) 8 = 0x9b05688c510e527f#64
  /-- The last two words. -/
  initial24 : readLE m (initialWords + 24#64) 8 = 0x5be0cd191f83d9ab#64
  /-- The guard can be read. -/
  guard : Shown (reads p) 8 (fs + 40#64, 8)
  /-- It is never written. -/
  guardFixed : Fixed (writes p) (fs + 40#64, 8)
  /-- The table can be read. -/
  table : Shown (reads p) 1 (padTable, 64)
  /-- It is never written. -/
  tableFixed : Fixed (writes p) (padTable, 64)
  /-- The bytes of the table. -/
  tableValue : slice m padTable 64 = 0x80 :: List.replicate 63 0

variable {p : Permissions} {lib : Library} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {fs : Word} {n : Nat}

private theorem fixed_read (keep : Frozen (user p) m heap) {a : Word} {n k i : Nat}
    (fixed : Fixed (writes p) (a, n)) (inside : i + k ≤ n) :
    readLE heap (a + BitVec.ofNat 64 i) k = readLE m (a + BitVec.ofNat 64 i) k := by
  have same (j : Nat) (lt : j < n) : heap (a + BitVec.ofNat 64 j) = m (a + BitVec.ofNat 64 j) :=
    keep _ (fixed _ (hits_offset lt))
  clear fixed
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readLE, readLE, ih (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      same (i + k) (by omega)]

private theorem fixed_first (keep : Frozen (user p) m heap) {a : Word} {n : Nat}
    (fixed : Fixed (writes p) (a, n)) (inside : 8 ≤ n) :
    readLE heap a 8 = readLE m a 8 := by
  simpa using fixed_read (i := 0) (k := 8) keep fixed (by omega)

/-- The facts survive changes of writable bytes. -/
theorem Program.frozen (h : Program p fs m) (keep : Frozen (user p) m heap) :
    Program p fs heap := by
  refine { h with
    methods := h.methods.frozen keep
    transform := ⟨keep.mapped h.transform.1 h.transform.2, h.transform.2⟩
    pointerValue := (fixed_first keep h.pointerFixed (by decide)).trans h.pointerValue
    initial0 := (fixed_first keep h.initialFixed (by decide)).trans h.initial0
    initial8 := (fixed_read (i := 8) keep h.initialFixed (by decide)).trans h.initial8
    initial16 := (fixed_read (i := 16) keep h.initialFixed (by decide)).trans h.initial16
    initial24 := (fixed_read (i := 24) keep h.initialFixed (by decide)).trans h.initial24
    tableValue := ?_ }
  rw [← h.tableValue]
  exact Core.Sha.slice_congr fun i lt => keep _ (h.tableFixed _ (hits_offset lt))

/-- The block function compresses the blocks at RSI into the state at RDI. -/
theorem leads_transform (prog : Program p fs m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 200#64, 200))
    (top : Shown (reads p) 8 (r 4, 8)) (state : Owned (reads p) (writes p) 1 (r 7, 32))
    (some : 0 < n) (fits : 64 * n < 2 ^ 64) (count : r 2 = BitVec.ofNat 64 n)
    (chunk : Shown (reads p) 1 (r 6, 64 * n)) (one : Apart (r 4 - 200#64, 208) (r 7, 32))
    (two : Apart (r 4 - 200#64, 208) (r 6, 64 * n)) (gap : Apart (r 7, 32) (r 6, 64 * n)) :
    Leads p lib ⟨8660928#64, r, f, m, fs⟩ (Returned saved ⟨8660928#64, r, f, m, fs⟩
      [(r 4 - 200#64, 200), (r 7, 32)] fun _ heap => chaining heap (r 7) =
        rounds (chaining m (r 7)) (slice m (r 6) (64 * n))) := by
  have size : (r 2).toNat = n := by
    rw [count, BitVec.toNat_ofNat]
    omega
  obtain ⟨guard, guardFixed⟩ := (⟨prog.guard, prog.guardFixed⟩ : _ ∧ _)
  have call : TransformCall p ⟨8660928#64, r, f, m, fs⟩ := by
    refine ⟨rfl, prog.transform, ⟨top.read, link⟩, df, ⟨stack.read, stack.write⟩,
      ⟨state.read, state.write⟩, ?_, ?_, guard.read, ?_, ?_⟩
    · rwa [size]
    · rw [size]
      exact chunk.read
    · simp only [size]
      intro q mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> dsimp only <;> region
    · simp only [size]
      intro q mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> dsimp only <;> region
  refine (transform_leads call).mono fun t done =>
    ⟨done.pc, done.top, done.kept, done.tls, done.direction, done.changes, done.out.trans ?_⟩
  rw [Core.Sha.argument_slice]
  congr 2
  rw [BitVec.toNat_mul, size]
  exact Nat.mod_eq_of_lt fits

end BtcLean.Impl.ISA.X86.CoreSha256
