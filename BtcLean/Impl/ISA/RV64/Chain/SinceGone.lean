import BtcLean.Impl.ISA.RV64.Chain.Coins.Through

/-!
# Steps that return blocks, one after the other

A destructor returns the blocks of an object in some order. `Since H gone S c m heap` says that at
most the blocks `gone` have been returned since the memory was `m`. All that the function has not
returned yet is as it was in `m`.

Checked claims:

* `Since.follow`: two such steps are one step.
* `Since.wide`: a longer list of returned blocks is right too.
* `Since.still`: a block that is apart from the returned blocks is in use.
* `Since.kept`, `Since.mine`: bytes in use that are apart from them stay.
* `Since.returned`: one more returned block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {ok : Word → Prop} {H : Heap ok} {S T gone back : List (Word × Nat)} {c d n : Nat}
  {m mid heap out : Memory} {a : Word}

/-- Two steps in a row that return blocks. -/
theorem Since.follow (h : Since H gone S c m mid) (k : Since H back S d mid heap) :
    Since H (gone ++ back) S (c + d) m heap := by
  refine ⟨fun x own gap => ?_, fun x own out => ?_, fun a j pos nonzero live ne => ?_,
    fun j all => ?_⟩
  · have gap := outside_iff.mp gap
    have first := h.keeps x own (outside_iff.mpr fun q mem => gap q (by
      rcases List.mem_append.mp mem with mem | mem <;> simp [mem]))
    have second := k.keeps x first.2 (outside_iff.mpr fun q mem => gap q (by
      rcases List.mem_append.mp mem with mem | mem <;> simp [mem]))
    exact ⟨second.1.trans first.1, second.2⟩
  · have out := outside_iff.mp out
    exact k.used x (h.used x own (outside_iff.mpr fun q mem =>
      out q (List.mem_append_left _ mem))) (outside_iff.mpr fun q mem =>
        out q (List.mem_append_right _ mem))
  · exact k.blocks a j pos nonzero (h.blocks a j pos nonzero live fun g mem =>
      ne g (List.mem_append_left _ mem)) fun g mem => ne g (List.mem_append_right _ mem)
  · refine k.room j (h.room _ ?_)
    rwa [Nat.add_assoc, Nat.add_comm d]

/-- A longer list of blocks. -/
theorem Since.wide (h : Since H gone S c m heap) (more : ∀ g ∈ gone, g ∈ back) :
    Since H back S c m heap := by
  refine ⟨fun x own gap => h.keeps x own (outside_iff.mpr fun q mem =>
      outside_iff.mp gap q ?_), fun x own out => h.used x own (outside_iff.mpr fun q mem =>
        outside_iff.mp out q (more q mem)), fun a j pos nonzero live ne =>
          h.blocks a j pos nonzero live fun g mem => ne g (more g mem), h.room⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact List.mem_append_left _ (more q mem)
  · exact List.mem_append_right _ mem

/-- A block that the step has not returned. -/
theorem Since.still (h : Since H gone S c m heap) (some : 0 < n) (nonzero : a ≠ 0#64)
    (live : H.block m a n) (off : ∀ g ∈ gone, Apart g (a, n)) (sizes : ∀ g ∈ gone, 0 < g.2) :
    H.block heap a n := by
  refine h.blocks a n some nonzero live fun g mem eq => off g mem a ?_ ?_
  · rw [Hits, eq, BitVec.sub_self]
    exact sizes g mem
  · rw [Hits, BitVec.sub_self]
    exact some

/-- Bytes in use that are apart from the returned blocks and from the ranges keep their values. -/
theorem Since.kept (h : Since H gone S c m heap) (own : H.Owned m a n)
    (off : ∀ g ∈ gone, Apart g (a, n)) (gap : ∀ q ∈ S, Apart q (a, n)) : Copy m heap a a n :=
  fun _ lt => h.keeps.byte own (fun q mem => (List.mem_append.mp mem |>.elim (off q)
    (gap q)).reads) lt

/-- Bytes in use that are apart from the returned blocks stay in use. -/
theorem Since.mine (h : Since H gone S c m heap) (own : H.Owned m a n)
    (off : ∀ g ∈ gone, Apart g (a, n)) : H.Owned heap a n := fun i lt =>
  h.used _ (own i lt) (outside_apart off (hits_offset lt))

/-- One more returned block. -/
theorem Since.returned (h : Since H gone S c m heap) (g : H.Release T heap out a n)
    (inside : ∀ q ∈ T, ∃ s ∈ S, Part q s) : Since H (gone ++ [(a, n)]) S c m out :=
  h.follow ((Since.release g).parts inside)

end BtcLean.Impl.ISA.RV64.Chain
