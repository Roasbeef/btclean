import BtcLean.Impl.ISA.X86.CoreRipemd160.Transform
import BtcLean.Impl.ISA.X86.CoreSha1.Transform
import BtcLean.Impl.ISA.X86.CoreShortHash.Block
import BtcLean.Impl.ISA.X86.CoreShortHashLibrary
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # Core's SHA-1 and RIPEMD-160 functions in the x86-64 program

  The methods call the block function directly. They read the stack guard, the
  initial words and, for the padding, a table. The program never writes any of
  these. The two classes share the initial words.

  Checked claims:
  * These facts hold after every change of writable bytes.
  * `leads_block`: the block function compresses 64 bytes.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (chaining)
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

/-- The linked address and code of each method. -/
def image : ShortHash → Service → CodeImage
  | .ripemd160, .construct => ⟨coreAMD64Ripemd160CtorBase, coreAMD64Ripemd160Ctor⟩
  | .ripemd160, .write => ⟨coreAMD64Ripemd160WriteBase, coreAMD64Ripemd160Write⟩
  | .ripemd160, .finalize => ⟨coreAMD64Ripemd160FinalizeBase, coreAMD64Ripemd160Finalize⟩
  | .sha1, .construct => ⟨coreAMD64Sha1CtorBase, coreAMD64Sha1Ctor⟩
  | .sha1, .write => ⟨coreAMD64Sha1WriteBase, coreAMD64Sha1Write⟩
  | .sha1, .finalize => ⟨coreAMD64Sha1FinalizeBase, coreAMD64Sha1Finalize⟩

/-- The checked run of the block function. -/
noncomputable def blockRun : (h : ShortHash) → BlockRun h
  | .ripemd160 => CoreRipemd160.run
  | .sha1 => CoreSha1.run

/-- The entry of the block function. -/
abbrev blockEntry : ShortHash → Word
  | .ripemd160 => 8647536#64
  | .sha1 => 8654000#64

/-- The first four initial words. -/
abbrev initialWords : Word := 13148000#64

/-- The table of the padding: the byte 0x80 and 63 zeros. -/
abbrev padTable : ShortHash → Word
  | .ripemd160 => 13147936#64
  | .sha1 => 13148032#64

/-- The code and data of a hash in memory. The stack guard is 40 bytes behind
the thread base `fs`. -/
structure Program (h : ShortHash) (p : Permissions) (fs : Word) (m : Memory) : Prop where
  /-- The methods are loaded. -/
  methods : Linked p (image h) m
  /-- The block function is loaded. -/
  block : (blockRun h).code.Loaded (user p) m
  /-- The guard can be read. -/
  guard : Shown (reads p) 8 (fs + 40#64, 8)
  /-- It is never written. -/
  guardFixed : Fixed (writes p) (fs + 40#64, 8)
  /-- The initial words can be read. -/
  initial : Shown (reads p) 16 (initialWords, 16)
  /-- They are never written. -/
  initialFixed : Fixed (writes p) (initialWords, 16)
  /-- The first two words. -/
  initial0 : readLE m initialWords 8 = 0xefcdab8967452301#64
  /-- The next two words. -/
  initial8 : readLE m (initialWords + 8#64) 8 = 0x1032547698badcfe#64
  /-- The table can be read. -/
  table : Shown (reads p) 1 (padTable h, 64)
  /-- It is never written. -/
  tableFixed : Fixed (writes p) (padTable h, 64)
  /-- The bytes of the table. -/
  tableValue : slice m (padTable h) 64 = 0x80 :: List.replicate 63 0

variable {h : ShortHash} {p : Permissions} {lib : Library} {m heap : Memory} {r : Nat → Word}
  {f : Flags} {fs : Word}

private theorem fixed_word (keep : Frozen (user p) m heap) {a : Word} {n i : Nat}
    (fixed : Fixed (writes p) (a, n)) (inside : i + 8 ≤ n) :
    readLE heap (a + BitVec.ofNat 64 i) 8 = readLE m (a + BitVec.ofNat 64 i) 8 := by
  have same (j : Nat) (lt : j < 8) : heap (a + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
      m (a + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (fixed _ (hits_offset (by omega)))
  simp only [readLE, same, Nat.reduceLT]

/-- The facts survive changes of writable bytes. -/
theorem Program.frozen (prog : Program h p fs m) (keep : Frozen (user p) m heap) :
    Program h p fs heap := by
  refine { prog with
    methods := prog.methods.frozen keep
    block := ⟨keep.mapped prog.block.1 prog.block.2, prog.block.2⟩
    initial0 := Eq.trans ?_ prog.initial0
    initial8 := (fixed_word (i := 8) keep prog.initialFixed (by decide)).trans prog.initial8
    tableValue := ?_ }
  · simpa using fixed_word (i := 0) keep prog.initialFixed (by decide)
  · rw [← prog.tableValue]
    exact Core.Sha.slice_congr fun i lt => keep _ (prog.tableFixed _ (hits_offset lt))

/-- The block function compresses the 64 bytes at RSI into the state at RDI. -/
theorem leads_block (h : ShortHash) (prog : Program h p fs m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 152#64, 152))
    (top : Shown (reads p) 8 (r 4, 8)) (state : Owned (reads p) (writes p) 1 (r 7, 20))
    (chunk : Shown (reads p) 1 (r 6, 64)) (one : Apart (r 4 - 152#64, 160) (r 7, 20))
    (two : Apart (r 4 - 152#64, 160) (r 6, 64)) (gap : Apart (r 7, 20) (r 6, 64)) :
    Leads p lib ⟨blockEntry h, r, f, m, fs⟩ (Returned saved ⟨blockEntry h, r, f, m, fs⟩
      [(r 4 - 152#64, 152), (r 7, 20)] fun _ heap => chaining heap (r 7) =
        h.rounds (chaining m (r 7)) (slice m (r 6) 64)) := by
  obtain ⟨guard, guardFixed⟩ := (⟨prog.guard, prog.guardFixed⟩ : _ ∧ _)
  have call : BlockCall (blockRun h) p ⟨blockEntry h, r, f, m, fs⟩ := by
    have loaded := prog.block
    clear prog
    refine ⟨by cases h <;> rfl, loaded, ⟨top.read, link⟩, df, ⟨stack.read, stack.write⟩,
      ⟨state.read, state.write⟩, chunk.read, guard.read, ?_, ?_⟩
    · intro q mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> dsimp only <;> region
    · intro q mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> dsimp only <;> region
  exact block_leads call

end BtcLean.Impl.ISA.X86.CoreShortHash
