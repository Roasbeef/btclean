import BtcLean.Impl.ISA.Core.CacheIndex
import BtcLean.Impl.ISA.Core.CacheLocs
import BtcLean.Impl.ISA.X86.CacheLookupEnter
import BtcLean.Impl.ISA.X86.StackHold

/-!
  # The eight places of a lookup in Core's signature cache on x86-64

  SignatureCache::Get multiplies each 32-bit word of the entry by the number of
  entries.

  Checked claim:
  * The array of the eight places holds indices of the table.
-/

namespace BtcLean.Impl.ISA.X86.CacheLookup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open CacheTables
open Core (CacheImports CacheTable Locs scaled read_four)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {T : CacheTable} {I : CacheImports} {sp fs guard back : Word}
  {base : Memory} {r : Nat → Word} {t : State}

/-- The place of a word of the entry as the code computes it. -/
theorem scaled32 {size : Nat} (small : size < 2 ^ 31) (pos : 0 < size) (x : Word) :
    ((((x.truncate 32).zeroExtend 64 : Word) * ((word size).truncate 32).zeroExtend 64) >>>
      32).toNat < size := by
  have short : ((word size).truncate 32).zeroExtend 64 = word size := by
    have : word size < 0x80000000#64 := Core.CacheIndex.below small
    bv_decide
  rw [short]
  refine scaled small pos ?_
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

/-- The code computes the eight places of the entry. -/
theorem places (h : At p sp fs T I guard back base r (live r T I) 104#64 t)
    (entry : UserSpan p.readable (r 6) 32) :
    CheckedArrives p t (fun u => At p sp fs T I guard back base r (live r T I) 256#64 u ∧
      Locs T.size sp 8 u.mem ∧ Changes (spots sp [(0#64, 32)]) t.mem u.mem ∧
      u.regs 6 = sp ∧ u.regs 8 = T.slots ∧ u.regs 9 = sp + 32#64) := by
  obtain ⟨code, ex⟩ := h.text .get rfl rfl
  have room : StackRoom p 4104 88 8 sp := h.world.room
  have sizeAt := h.world.fields.sizeAt
  have slotsAt := h.world.fields.slotsAt
  have sizeLoad := (h.world.object 232#64 4 (by decide)).1
  have slotsLoad := (h.world.object 208#64 8 (by decide)).1
  have small := h.world.layout.small
  have pos := h.world.layout.pos
  have byte (k : Nat) (le : k + 4 ≤ 32) : UserSpan p.readable (r 6 + BitVec.ofNat 64 k) 4 :=
    entry.field k 4 le
  have b0 : UserSpan p.readable (r 6) 4 := by simpa using byte 0 (by decide)
  have b1 := byte 4 (by decide)
  have b2 := byte 8 (by decide)
  have b3 := byte 12 (by decide)
  have b4 := byte 16 (by decide)
  have b5 := byte 20 (by decide)
  have b6 := byte 24 (by decide)
  have b7 := byte 28 (by decide)
  have keepH := h
  cache_open h t as q f mem top kept df
  replace sizeAt : readLE mem (T.place + 232#64) 4 = word T.size := sizeAt
  replace slotsAt : readLE mem (T.place + 208#64) 8 = T.slots := slotsAt
  have r12 : q 12 = T.place := kept 12 (by decide)
  have r14 : q 14 = r 6 := kept 14 (by decide)
  have done : Changes (spots sp [(0#64, 32)]) mem mem := .refl
  have locs : Locs T.size sp 0 mem := .nil
  x86_loads code room [top, r12, r14, sizeAt, slotsAt]
  x86_hold room done code ex locs with [top, r12, r14] :=
    locs.push (by decide) (BitVec.add_zero sp).symm (scaled32 small pos _) small
  iterate 6
    x86_hold room done code ex locs with [top, r12, r14] :=
      locs.push (by decide) rfl (scaled32 small pos _) small
  refine StackReads.hold room done code ex (by decide) (by decide)
    (locs.push (by decide) rfl (by rw [BitVec.mul_comm]; exact scaled32 small pos _) small)
    fun out done code locs => ?_
  x86_block code 256
  exact ⟨by dsimp only; decide, _, .refl, keepH.write quiet_moving
    ⟨rfl, top, by cache_kept kept with [], rfl, df⟩ done (by decide), locs, done, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CacheLookup
