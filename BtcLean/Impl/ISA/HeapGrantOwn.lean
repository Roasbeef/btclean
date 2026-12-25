import BtcLean.Impl.ISA.HeapTrail

/-!
  # A request that also writes to the caller's blocks

  A constructor may fill an object of its caller and ask for storage in one
  call.

  Checked claims:
  * The routine keeps its account if the object lies in its stack or in one
    of its blocks.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {base m heap start : Memory}
  {mine news rs qs : List (Word × Nat)} {k n : Nat} {a : Word}

/-- A request adds its block. -/
theorem HeapWork.grantOwn (h : HeapWork H S base m mine (k + units n))
    (g : H.Grant rs m heap n a)
    (inside : ∀ r ∈ rs, ∃ q ∈ S :: mine, Part r q) (pos : 0 < n) :
    HeapWork H S base heap ((a, n) :: mine) k := by
  have free x (hit : Hits (a, n) x) : ¬H.taken m x := by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact g.fresh i lt
  refine ⟨fun i lt => g.taken _ (h.stack i lt), ?_, ?_, ?_, ?_, ?_, ?_, g.room _ h.room,
    fun b j pos old => g.blocks _ _ (h.older b j pos old)⟩
  · intro x own gap
    have old := h.keeps x own gap
    refine ⟨(g.kept x old.2 (outside_iff.mpr fun r mem hit => ?_)).trans old.1, g.taken x old.2⟩
    obtain ⟨q, mem', part⟩ := inside r mem
    rcases List.mem_cons.mp mem' with rfl | mem'
    · exact outside_iff.mp gap _ List.mem_cons_self (part x hit)
    · exact h.fresh q mem' x (part x hit) own
  · exact List.forall_mem_cons.mpr ⟨g.live, fun b mem => g.blocks _ _ (h.live b mem)⟩
  · exact List.forall_mem_cons.mpr ⟨fun x hit own => free x hit (h.old own), h.fresh⟩
  · exact List.forall_mem_cons.mpr ⟨fun x hit own => free x hit (h.stack.hit own), h.away⟩
  · exact List.pairwise_cons.mpr ⟨fun b mem x hit own =>
      free x hit ((Heap.block_owned (h.live b mem)).hit own), h.apart⟩
  · exact List.forall_mem_cons.mpr ⟨⟨g.span, pos⟩, h.usable⟩

/-- The bound on the changes also grows by the new block. -/
theorem HeapTrail.grantOwn (h : HeapTrail H rs start m news) (g : H.Grant qs m heap n a)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs ++ news, Part q r) :
    HeapTrail H rs start heap ((a, n) :: news) := by
  refine ⟨(h.next g.keeps inside).keeps, List.forall_mem_cons.mpr ⟨?_, h.fresh⟩⟩
  intro x hit own
  by_contra none
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact g.fresh i lt (h.keeps _ own (outside_iff.mpr fun r mem hit => none ⟨r, mem, hit⟩)).2

end BtcLean.Impl.ISA
