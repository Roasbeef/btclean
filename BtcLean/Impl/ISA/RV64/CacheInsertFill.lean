import BtcLean.Impl.ISA.RV64.CacheInsertHeld
import BtcLean.Impl.ISA.RV64.FrameWrites

/-!
  # The frame of the insertion into Core's signature cache on RV64

  The code multiplies each 32-bit word of the entry by the number of entries.
  The upper half of the product is one of the eight places. The code also keeps
  a pointer to six of the words.

  Checked claims:
  * Each store adds a place or a pointer, or it leaves them as they are.
-/

namespace BtcLean.Impl.ISA.RV64.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs read_four scaled)
open scoped CoreTap
open Eval.WitnessHash (saved_all)
open scoped Eval.WitnessHash
open Hasher
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The first `n` places and the first `j` pointers are in the frame. -/
def Filled (size : Nat) (sp : Word) (n j : Nat) (m : Memory) : Prop :=
  Locs size (sp + 136#64) n m ∧
    ∀ k < j, readLE m (sp + word (8 * k)) 8 = sp + (328#64 + word (4 * k))

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp cell guard e : Word}
  {m : Memory} {r : Nat → Word} {size n j w : Nat} {o v : Word}

/-- A store to another part of the frame. -/
theorem Filled.skip (h : Filled size sp n j m)
    (one : ∀ i : Fin (4 * n), w ≤ (136#64 + BitVec.ofNat 64 i.val - o).toNat)
    (two : ∀ i : Fin (8 * j), w ≤ (0#64 + BitVec.ofNat 64 i.val - o).toNat) :
    Filled size sp n j (storeLE w m (sp + o) v) := by
  refine ⟨h.1.skip (.atOffsets _ one), fun k lt => ?_⟩
  have gap : DisjointRead (sp + o) w (sp + 0#64) (8 * j) := .atOffsets _ two
  rw [BitVec.add_zero] at gap
  rw [DisjointRead.read_store (gap.field (8 * k) 8 (by omega))]
  exact h.2 k lt

/-- A store of the next place. -/
theorem Filled.push (h : Filled size sp n j m) (few : n < 8 ∧ j ≤ 6)
    (at_ : o = 136#64 + word (4 * n)) (small : v.toNat < size) (bound : size < 2 ^ 31) :
    Filled size sp (n + 1) j (storeLE 4 m (sp + o) v) := by
  refine ⟨h.1.push few.1 (by rw [at_, BitVec.add_assoc]) small bound, fun k lt => ?_⟩
  have gap : DisjointRead (sp + o) 4 (sp + word (8 * k)) 8 := by
    refine .atOffsets _ fun i => ?_
    have := i.isLt
    rw [at_, word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [DisjointRead.read_store gap]
  exact h.2 k lt

/-- A store of the next pointer. -/
theorem Filled.link (h : Filled size sp n j m) (few : n ≤ 8 ∧ j < 6) (at_ : o = word (8 * j))
    (value : v = sp + (328#64 + word (4 * j))) :
    Filled size sp n (j + 1) (storeLE 8 m (sp + o) v) := by
  subst at_ value
  refine ⟨h.1.skip (.atOffsets _ fun i => ?_), fun k lt => ?_⟩
  · have := i.isLt
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  by_cases last : k = j
  · subst last
    exact Scan.read_eight ..
  have gap : DisjointRead (sp + word (8 * j)) 8 (sp + word (8 * k)) 8 := by
    refine .atOffsets _ fun i => ?_
    have := i.isLt
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [DisjointRead.read_store gap]
  exact h.2 k (by omega)

/-- A store at the stack pointer that establishes a fact about the memory. -/
theorem holdTop {R : Routine} {os : List (Word × Nat)} {heap : Memory} {pc : Word}
    {post : State → Prop} {J : Memory → Prop} (env : Env R p sp m)
    (done : Changes (spots sp os) m heap) (slot : Slot R 0#64 w) (listed : Listed os 0#64 w)
    (now : J (storeLE w heap (sp + 0#64) v))
    (run : ∀ heap, Changes (spots sp os) m heap → J heap → CheckedArrives p ⟨pc, r, heap⟩ post) :
    DataAccess p.writable sp w ∧ CheckedArrives p ⟨pc, r, storeLE w heap sp v⟩ post := by
  have := env.hold done slot listed now run
  rwa [BitVec.add_zero] at this

/-- A byte of the entry can be read. -/
theorem byte (w : World p frame.zone sp T I cell guard m) (at_ : e = sp + 320#64) (k : Nat)
    (lt : k < 32) : DataAccess p.readable (e + BitVec.ofNat 64 k) 1 := by
  refine ⟨Nat.mod_one _, ?_⟩
  rw [at_, BitVec.add_assoc]
  exact part w.read _ 1 (by
    have : (320#64 + BitVec.ofNat 64 k - frame.zone.1).toNat = 4480 + k := by
      rw [show frame.zone.1 = 18446744073709547456#64 from rfl, BitVec.toNat_sub,
        BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [this]
    change 4480 + k + 1 ≤ 4512
    omega)

/-- A pointer as the code computes it. -/
theorem pointer (at_ : e = sp + 320#64) (k : Nat) (lt : k < 6) :
    e + BitVec.ofNat 64 (8 + 4 * k) = sp + (328#64 + word (4 * k)) := by
  rw [at_, BitVec.add_assoc]
  exact congrArg (sp + ·) ((by decide : ∀ k < 6,
    320#64 + BitVec.ofNat 64 (8 + 4 * k) = 328#64 + word (4 * k)) k lt)

/-- A field of the object from the address of the table. -/
theorem near {x : Word} (a b : Word) (h : a = 208#64 + b) : x + a = x + 208#64 + b := by
  rw [h, BitVec.add_assoc]

-- The next tactics name the facts of the theorems that use them.
set_option hygiene false in
/-- Follow a store to a part of the frame without places and pointers. -/
scoped macro (name := skipStore) "skip_store" : tactic =>
  `(tactic| rv_hold env done code ex here coreRV64CuckooInsert part with [r8, r9, top] :=
      part.skip (by decide) (by decide))

set_option hygiene false in
/-- Follow the store of a place. -/
scoped macro (name := placeStore) "place_store" : tactic =>
  `(tactic| rv_hold env done code ex here coreRV64CuckooInsert part with [r8, r9, top] :=
      part.push (by decide) rfl (scaled small pos (read_four _ _)) small)

set_option hygiene false in
/-- Follow the store of a pointer. -/
scoped macro (name := linkStore) "link_store " k:num : tactic =>
  `(tactic| rv_hold env done code ex here coreRV64CuckooInsert part with [r8, r9, top] :=
      part.link (by decide) rfl (pointer at_ $k (by decide)))

set_option hygiene false in
/-- Discharge the loads from the entry and from the frame. -/
scoped macro (name := entryLoads) "entry_loads" : tactic =>
  `(tactic| (simp only [r8, top]
             rv_loads [first, byte h.world at_ _ (by decide), env.get (by decide)]))

end BtcLean.Impl.ISA.RV64.CacheInsert
