import BtcLean.Impl.ISA.RV64.CoreRipemd160.Run
import BtcLean.Impl.ISA.RV64.CoreSha1.Run
import BtcLean.Impl.ISA.RV64.CoreSha256.Program
import BtcLean.Impl.ISA.RV64.CoreShortHash.Block
import BtcLean.Impl.ISA.RV64.CoreShortHashLibrary

/-!
  # Core's SHA-1 and RIPEMD-160 functions in the RV64 program

  The methods call the block function directly. They read the stack guard and,
  for the padding, a table. The program never writes any of these.

  Checked claims:
  * These facts hold after every change of writable bytes.
  * `leads_block`: the block function compresses 64 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (chaining)
open BtcLean.Impl.ISA.Core.Sha (slice)
open CoreSha256 (helpers)
open Wide

/-- The linked address and code of each method. -/
def image : ShortHash → Service → CodeImage
  | .ripemd160, k => ⟨k.base .ripemd160, k.code .ripemd160⟩
  | .sha1, k => ⟨k.base .sha1, k.code .sha1⟩

/-- The checked run of the block function. -/
noncomputable def blockRun : (h : ShortHash) → BlockRun h
  | .ripemd160 => CoreRipemd160.run
  | .sha1 => CoreSha1.run

/-- The entry of the block function. -/
abbrev blockEntry : ShortHash → Word
  | .ripemd160 => 6673746#64
  | .sha1 => 6683594#64

/-- The table of the padding: the byte 0x80 and 63 zeros. -/
abbrev padTable : ShortHash → Word
  | .ripemd160 => 10164240#64
  | .sha1 => 10164304#64

/-- The code and data of a hash in memory. The stack guard is the one of the SHA-256
functions. -/
structure Program (h : ShortHash) (p : Permissions) (cell : Word) (m : Memory) : Prop where
  /-- The stack guard and its pointer. -/
  common : CoreSha256.Program p cell m
  /-- The methods are loaded. -/
  methods : Linked p (image h) m
  /-- The block function is loaded. -/
  block : (blockRun h).code.Loaded p m
  /-- The table can be read. -/
  table : Shown p.readable 1 (padTable h, 64)
  /-- It is never written. -/
  tableFixed : Fixed p.writable (padTable h, 64)
  /-- The bytes of the table. -/
  tableValue : slice m (padTable h) 64 = 0x80 :: List.replicate 63 0

variable {h : ShortHash} {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory}
  {r : Nat → Word}

/-- The facts survive changes of writable bytes. -/
theorem Program.frozen (prog : Program h p cell m) (keep : Frozen p m heap) :
    Program h p cell heap := by
  refine { prog with
    common := prog.common.frozen keep
    methods := prog.methods.frozen keep
    block := ⟨keep.mapped prog.block.1 prog.block.2, prog.block.2⟩
    tableValue := ?_ }
  rw [← prog.tableValue]
  exact Core.Sha.slice_congr fun i lt => keep _ (prog.tableFixed _ (hits_offset lt))

private theorem frames : (blockRun .ripemd160).frame = 288 ∧ (blockRun .sha1).frame = 304 :=
  ⟨rfl, rfl⟩

/-- The block function compresses the 64 bytes at A1 into the state at A0. -/
theorem leads_block (h : ShortHash) (prog : Program h p cell m) (cover : lib.Covers (helpers p))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 304#64, 304))
    (state : Owned p.readable p.writable 8 (r 10, 20)) (chunk : Shown p.readable 1 (r 11, 64))
    (one : Apart (r 2 - 304#64, 304) (r 10, 20)) (two : Apart (r 2 - 304#64, 304) (r 11, 64))
    (gap : Apart (r 10, 20) (r 11, 64)) :
    Leads p lib ⟨blockEntry h, r, m⟩ (Returned ⟨blockEntry h, r, m⟩ [(r 2 - 304#64, 304),
      (r 10, 20)] fun _ heap => chaining heap (r 10) =
        h.rounds (chaining m (r 10)) (slice m (r 11) 64)) := by
  have top : (r 2).toNat % 8 = 0 := by
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed⟩ :=
    (⟨prog.common.slot, prog.common.slotFixed, prog.common.slotValue, prog.common.guard,
      prog.common.guardFixed⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  have call : BlockCall (blockRun h) p ⟨blockEntry h, r, m⟩ cell := by
    have loaded := prog.block
    clear prog
    cases h <;>
    · refine ⟨rfl, loaded, link, top, ⟨?_, ?_⟩, state.aligned, ⟨state.read, state.write⟩,
        chunk.read, ⟨⟨slot.aligned, slot.read⟩, slotValue⟩, ⟨guard.aligned, guard.read⟩, ?_, ?_⟩
      · simp only [frames]
        region
      · simp only [frames]
        region
      · intro q mem
        simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> region
      · intro q mem
        simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> region
  refine Leads.of ((block_served call (CoreSha256.reverses cover)).mono fun t done => ?_)
  obtain ⟨⟨back, kept, result⟩, changes⟩ := done
  refine ⟨⟨back, kept 2 (by decide), fun j mem => kept j (.tail _ mem)⟩, ?_, result⟩
  clear prog
  cases h <;>
  · refine changes.parts fun q mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · refine ⟨_, .head _, ?_⟩
      simp only [frames]
      region
    · exact ⟨_, .tail _ (.head _), .refl⟩

end BtcLean.Impl.ISA.RV64.CoreShortHash
