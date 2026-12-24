import BtcLean.Impl.ISA.X86.GoKept

/-!
  # Records in a Go frame that a callee writes on x86-64

  A routine passes the address of a record in its own frame, and the callee
  stores its result there.

  Checked claims:
  * The callee owns the record.
  * The return keeps the known words outside the record and the spill slots.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g ret base : Word}
  {depth d slots cost more off n : Nat} {I : Word → Prop} {start first m heap : Memory}
  {l : Fields} {u : State} {ws : List (Word × Nat)} {rs : List (Nat × Nat)}

/-- A record in the frame of the caller belongs to the callee. The callee uses
the frame only below the offset `off`. -/
theorem Kept.part (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth) (away : slots ≤ 8 + off)
    (fits : off + n ≤ L.top) : GoOwned p H ⟨u.regs 4, d, slots⟩ I (sp + word off) n u.mem := by
  have low := h.frame.held.deep
  have top := (h.frame.held.base h.frame.held.write).1
  dsimp only at low top
  have down : (sp - 8).toNat = sp.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have inner : (sp - 8 - word d).toNat = sp.toNat - 8 - d := by
    rw [StackArea.below_nat (by omega), down]
  have frame := at_.frame h.frame (by omega)
  have slot := frame.slot fits
  rw [at_.1.stack]
  refine ⟨h.frame.held.high h.frame.held.read fits, h.frame.held.high h.frame.held.write fits,
    slot.mono fun _ s => s.deeper (by dsimp only; omega), ⟨slot.1, fun i hi => ?_⟩,
    h.frame.spare fits⟩
  unfold StackArea.Off
  dsimp only
  rw [BitVec.toNat_sub, inner, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The return of a callee that writes listed records of the frame, apart from
the runtime. -/
theorem Kept.visited (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) ws more u.mem heap)
    (cover : ∀ w ∈ ws, ∃ r ∈ rs, w = (sp + word r.1, r.2)) (avoid : Avoid l rs L.top)
    (fits : ∀ r ∈ rs, L.Fits r.1 r.2) :
    Kept p H L sp g depth I start first l (cost + more) heap :=
  h.step (rs := rs) (at_.effect h.frame deep e fun w mem => by
    obtain ⟨r, one, eq⟩ := cover w mem
    exact .inr ⟨_, List.mem_map_of_mem one, eq ▸ .refl _⟩) avoid fits

end BtcLean.Impl.ISA.X86
