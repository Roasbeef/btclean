import BtcLean.Impl.ISA.RV64.Chain.Step.VerdictAt

/-!
  # Ranges that keep their bytes and their blocks

  Checked claims:
  * `copy_part`: a part of a range that keeps its bytes keeps its bytes.
  * `Since.settled`, `Moved.settled`: the ranges outside a step keep their bytes and blocks.
  * `VerdictAt.settled`: a verdict in such ranges survives.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The ranges `D` have the same bytes in both memories. The blocks among them are still live. -/
structure Settled {ok : Word → Prop} (H : Heap ok) (D : List (Word × Nat)) (m heap : Memory) :
    Prop where
  /-- The bytes. -/
  copies : ∀ q ∈ D, Copy m heap q.1 q.1 q.2
  /-- The blocks. -/
  blocks : ∀ a k, 0 < k → a ≠ 0#64 → (a, k) ∈ D → H.block m a k → H.block heap a k

section Steps

variable {ok : Word → Prop} {H : Heap ok} {D E gone S rs news : List (Word × Nat)}
  {m mid heap : Memory} {c : Nat}

/-- A part of a range that keeps its bytes keeps its bytes. -/
theorem copy_part {q b : Word × Nat} (h : Copy m heap b.1 b.1 b.2) (part : Part q b) :
    Copy m heap q.1 q.1 q.2 := fun j lt => by
  have hit : Hits b (q.1 + BitVec.ofNat 64 j) := part _ <| by
    rw [Hits, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans_lt lt
  have := h _ hit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm b.1, BitVec.sub_add_cancel] at this

/-- Nothing has happened. -/
theorem Settled.refl : Settled H D m m := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ live => live⟩

/-- Two steps in a row. -/
theorem Settled.trans (h : Settled H D m mid) (k : Settled H D mid heap) : Settled H D m heap :=
  ⟨fun q mem j lt => (k.copies q mem j lt).trans (h.copies q mem j lt),
    fun a j pos nonzero mem live =>
      k.blocks a j pos nonzero mem (h.blocks a j pos nonzero mem live)⟩

/-- Fewer ranges. -/
theorem Settled.mono (h : Settled H D m heap) (sub : ∀ q ∈ E, q ∈ D) : Settled H E m heap :=
  ⟨fun q mem => h.copies q (sub q mem), fun a j pos nonzero mem =>
    h.blocks a j pos nonzero (sub _ mem)⟩

/-- The ranges outside a step of the program. -/
theorem Since.settled (step : Since H gone S c m heap) (some : ∀ b ∈ gone, 0 < b.2)
    (own : ∀ q ∈ D, H.Owned m q.1 q.2) (gap : ∀ q ∈ D, ∀ s ∈ gone ++ S, Apart s q) :
    Settled H D m heap :=
  ⟨fun q mem _ lt => step.keeps.byte (own q mem) (fun s other => (gap q mem s other).reads) lt,
    fun a k pos nonzero mem live => step.blocks a k pos nonzero live fun b other =>
      (apart_ne (gap _ mem b (List.mem_append_left _ other)) (some b other) pos).symm⟩

/-- The ranges outside a step of a function that owns other memory. -/
theorem Moved.settled (step : Moved H rs c m heap news) (own : ∀ q ∈ D, H.Owned m q.1 q.2)
    (gap : ∀ q ∈ D, ∀ s ∈ rs, Apart s q) : Settled H D m heap :=
  ⟨fun q mem => step.copy (own q mem) (gap q mem), fun a k pos nonzero mem live =>
    step.blocks a k pos nonzero live (gap _ mem)⟩

end Steps

variable {p : Permissions} {H : Heap (Data p)} {a mode code : Word} {ts bs : List (Word × Nat)}
  {m heap : Memory} {n : Nat}

private theorem string_settled (h : StringAt p H a n bs m) (copy : Copy m heap a a 32)
    (blocks : ∀ d k, 0 < k → d ≠ 0#64 → (d, k) ∈ bs → H.block m d k → H.block heap d k) :
    StringAt p H a n bs heap := by
  obtain ⟨size, d, ptr, place⟩ := h
  refine ⟨by rv_fact, d, by rv_fact, ?_⟩
  rcases place with short | ⟨cap, rfl, fit, small, room, nonzero, mine, live, off⟩
  · exact .inl short
  · exact .inr ⟨cap, rfl, fit, small, by rv_fact, nonzero, mine,
      blocks d _ (Nat.succ_pos cap) nonzero (.head _) live, off⟩

/-- A verdict survives if its ranges keep their bytes and blocks. -/
theorem VerdictAt.settled (h : VerdictAt p H a mode code ts m)
    (same : Settled H (verdictParts a ts) m heap) : VerdictAt p H a mode code ts heap := by
  obtain ⟨object, mode, code, ⟨n, k, bs, cs, rfl, one, two, off⟩, apart⟩ := h
  have copy : Copy m heap a a 72 := same.copies _ (.head _)
  exact ⟨object, by rv_fact, by rv_fact, ⟨n, k, bs, cs, rfl,
    string_settled one (copy_slice (o := 8) copy (by decide)) fun d k pos nonzero mem =>
      same.blocks d k pos nonzero (.tail _ (List.mem_append_left _ mem)),
    string_settled two (copy_slice (o := 40) copy (by decide)) fun d k pos nonzero mem =>
      same.blocks d k pos nonzero (.tail _ (List.mem_append_right _ mem)), off⟩, apart⟩

end BtcLean.Impl.ISA.RV64.Chain
