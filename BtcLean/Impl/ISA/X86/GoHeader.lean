import BtcLean.Impl.ISA.X86.ExecuteCloneByte
import BtcLean.Impl.ISA.X86.GoKept

/-!
  # A record copied inside a Go frame on x86-64

  Go moves a local record with 16-byte loads and stores. The fields of the
  copy have the values of the fields of the original.

  Checked claims:
  * After the copy the frame holds the fields of the record at both places.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g : Word} {depth cost : Nat}
  {I : Word → Prop} {start first m heap : Memory} {l : Fields}

/-- Equal bytes give equal words. -/
private theorem read_moved {a b : Word} {size : Nat}
    (same : ∀ i < size, heap (a + word i) = m (b + word i)) (off k : Nat) (fits : off + k ≤ size) :
    readLE heap (a + word off) k = readLE m (b + word off) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have byte := same (off + k) (by omega)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte
    rw [readLE, readLE, ih (by omega)]
    exact congrArg (fun x : BitVec 8 => _ ||| (x.zeroExtend 64 <<< (8 * k))) byte

/-- The routine copies a record of `size` words from the offset `src` to the
offset `dst` of its frame. The fields `x` are relative to the record. -/
theorem Kept.transfer (h : Kept p H L sp g depth I start first l cost m) {src dst size : Nat}
    (x : Fields) (copy : heap = Execute.copyFields m (sp + word src) (sp + word dst) size)
    (few : size ≤ 36) (avoid : Avoid l [(dst, 8 * size)] L.top) (fits : L.Fits dst (8 * size))
    (moved : ∀ q ∈ x, (src + q.1, q.2) ∈ l ∧ q.1 + q.2.1 ≤ 8 * size) :
    Kept p H L sp g depth I start first (x.map (fun q => (dst + q.1, q.2)) ++ l) cost heap := by
  have writes : Changes [(sp + word dst, 8 * size)] m heap := by
    rw [copy]
    exact .framed (Execute.copyFields_span _ _ _ size size le_rfl few) (List.mem_singleton_self _)
  have kept := h.wrote (k := 0) (rs := [(dst, 8 * size)]) writes (Nat.zero_le _)
    (fun w mem => .inr ⟨_, .head _, by obtain rfl := List.mem_singleton.mp mem; exact .refl _⟩)
    avoid (by simpa using fits)
  refine { kept with holds := fun q mem => ?_, inside := fun q mem => ?_ }
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, one, rfl⟩ := List.mem_map.mp mem
      obtain ⟨old, inner⟩ := moved q one
      have bytes : ∀ i < 8 * size, heap (sp + word dst + word i) = m (sp + word src + word i) :=
        fun i hi => by rw [copy]; exact Execute.cloneByte few hi
      have eq := read_moved bytes q.1 q.2.1 inner
      rw [BitVec.add_assoc, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add] at eq
      exact eq.trans (h.holds _ old)
    exact kept.holds q mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q, one, rfl⟩ := List.mem_map.mp mem
    have inner := (moved q one).2
    have := fits.inside
    dsimp only
    omega
  exact kept.inside q mem

/-- Every field of a copied record is a known field of the original. -/
macro (name := movedMem) "moved_mem" : tactic =>
  `(tactic| (
    repeat
      refine List.forall_mem_cons.mpr
        ⟨⟨(by dsimp only; field_mem), (by dsimp only; decide)⟩, ?_⟩
    exact List.forall_mem_nil _))

end BtcLean.Impl.ISA.X86
