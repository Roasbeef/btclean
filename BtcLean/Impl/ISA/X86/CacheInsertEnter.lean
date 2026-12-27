import BtcLean.Impl.ISA.Core.CacheLocs
import BtcLean.Impl.ISA.QuadEqual
import BtcLean.Impl.ISA.X86.CacheAging

/-!
  # The entry of the insertion into Core's signature cache on x86-64

  CuckooCache::cache::insert gets the new entry by value on the stack. It
  copies the entry into its own frame.

  Checked claims:
  * The prologue saves the registers and the stack guard and copies the entry.
  * Between two moves every entry of the table and the current entry meet the
    condition of the cache.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs)
open ShaReply (argument)
open StackBlock (Within spots)

set_option maxRecDepth 65536

/-- The linked address of the function. -/
abbrev here : Word := coreAMD64CuckooInsertBase

/-- The function with its 200-byte frame. The block has room for the one call,
which needs 32 bytes. -/
abbrev frame : Frame where
  base := here
  code := coreAMD64CuckooInsert
  table := [(152#64, 3), (160#64, 5), (168#64, 12), (176#64, 13), (184#64, 14), (192#64, 15)]
  own := 136#64
  depth := 32
  size := 200
  free := [(18446744073709551584#64, 168)]

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base m heap : Memory} {r g : Nat → Word} {f : Flags} {t : State} {P : List UInt8 → Prop}
  {os qs : List (Word × Nat)}

/-- The facts at a point of the function. RBX addresses the table. The other
saved registers are temporary. -/
structure At (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (off : Word) (t : State) : Prop where
  /-- The point in the code. -/
  body : Body frame p sp fs T I guard back T.moving base r t.regs off t
  /-- The table. -/
  object : t.regs 3 = T.place + 208#64

/-- The function calls the code that ages the table. -/
theorem enter (w : World p frame.zone sp fs T I guard m) (top : r 4 = sp + 200#64)
    (place : r 7 = T.place + 208#64) (link : readLE m (sp + 200#64) 8 = back)
    (df : (r dfSlot).getLsbD 0 = false) (entry : UserSpan p.readable (sp + 208#64) 32) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => ∃ q f heap,
      t = ⟨CacheAging.here, put q 4 (sp - 8), f, storeLE 8 heap (sp - 8) (here + 76#64), fs⟩ ∧
      At p sp fs T I guard back m r 76#64 ⟨here + 76#64, q, f, heap, fs⟩ ∧
      q 7 = T.place + 208#64 ∧ Changes (spots sp [(32#64, 168)]) m heap ∧
      argument heap (sp + 32#64) 32#64 = argument m (sp + 208#64) 32#64) := by
  obtain ⟨code, ex⟩ := w.linked .insert
  replace code : Mapped here coreAMD64CuckooInsert m := code
  replace ex : UserSpan p.executable here coreAMD64CuckooInsert.size := ex
  have room : StackRoom p 32 200 8 sp := w.room
  have tls : UserSpan p.readable (fs + 40#64) 8 := w.guardCell.area.1
  have gap2 : DisjointRead (sp - BitVec.ofNat 64 32) 240 (fs + 40#64) 8 :=
    reads w.guardCell.area.2
  have value2 := w.guardCell.at_
  have low : UserSpan p.readable (sp + 208#64) 16 := by simpa using entry.field 0 16 (by decide)
  have high : UserSpan p.readable (sp + 224#64) 16 := by
    simpa [BitVec.add_assoc] using entry.field 16 16 (by decide)
  x86_walk code ex room [top, place, StackReads.foreign gap2, value2]
  clear * - w top place link df entry
  refine ⟨by dsimp only; decide, _, .refl, _, _, _, rfl, ⟨Body.start (F := frame)
    (os := [(32#64, 168)]) w ⟨rfl, rfl, fun _ _ => rfl, rfl, df⟩ ?_ (by decide) ?_, rfl⟩, place,
    ?_, ?_⟩
  · spot_changes
  · simp only [Slots, Frame.values, List.map_cons, List.map_nil, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [link]
  · spot_changes
  · refine argument_quad.mpr fun i lt => ?_
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;>
      · simp only [word, Nat.reduceMul, BitVec.reduceOfNat, BitVec.add_assoc, BitVec.reduceAdd,
          BitVec.add_zero]
        stack_reads

end BtcLean.Impl.ISA.X86.CacheInsert
